import Mathlib.Data.Fin.Tuple.Sort
import Bounds.Statements
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
open SimpleGraph
namespace RamseyFrame
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Small (G : SimpleGraph V) (s : Finset V) (k : Nat) := ∀ t ⊆ s, G.IsIndepSet (t : Set V) → t.card < k
def N (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) := s.filter (G.Adj v)
def H (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) := (s \ N G s v).erase v
theorem belongsH {s : Finset V} {v z : V} : z∈H G s v ↔ z∈s ∧ z ≠ v ∧ ¬G.Adj v z := by
  simp [H,N]; tauto
theorem neighborsIndependent (tri : G.CliqueFree 3) (s : Finset V) (v : V) :
    G.IsIndepSet (N G s v : Set V) := by
  intro x hx y hy neq edge
  obtain ⟨_,vx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,vy⟩ := Finset.mem_filter.mp hy
  have rel : G.IsClique (↑({v,x,y} : Finset V) : Set V) := by
    intro a ha b hb ab
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | exact False.elim (ab rfl) | assumption | apply SimpleGraph.Adj.symm; assumption
  exact tri _ ⟨rel,by simp [vx.ne,vy.ne,neq]⟩
theorem nonneighborsSmall {s : Finset V} {v : V} (hv : v∈s) {k : Nat}
    (small : Small G s (k+1)) : Small G (H G s v) k := by
  intro t sub ind
  have tsub (z : V) (hz:z∈t) := belongsH.mp (sub hz)
  have away : v∉t := fun h => (tsub v h).2.1 rfl
  have ok : G.IsIndepSet (↑(insert v t : Finset V) : Set V) := by
    intro x hx y hy ne edge
    simp only [Finset.mem_coe,Finset.mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact ne rfl
    · exact (tsub _ hy).2.2 edge
    · exact (tsub _ hx).2.2 edge.symm
    · exact ind hx hy ne edge
  have n := small (insert v t) (Finset.insert_subset hv (fun z hz => (tsub z hz).1)) ok
  rw [Finset.card_insert_of_notMem away] at n
  omega
theorem sizes {s : Finset V} {v : V} (hv:v∈s) : (H G s v).card + (N G s v).card + 1 = s.card := by
  have sub : N G s v ⊆ s := Finset.filter_subset ..
  have h := Finset.card_sdiff_add_card_eq_card sub
  have mem : v∈s\N G s v := Finset.mem_sdiff.mpr ⟨hv,by simp [N]⟩
  have remove := Finset.card_erase_add_one mem
  unfold H
  omega
theorem obstruction {s : Finset V} {v : V} {k : Nat} (small : Small G s k)
    (left right : Finset V) (subL:left ⊆ H G s v) (subR:right ⊆ N G s v)
    (indL:G.IsIndepSet (left : Set V)) (indR:G.IsIndepSet (right : Set V))
    (across : ∀ x∈left, ∀ y∈right, ¬G.Adj x y) : left.card + right.card < k := by
  have dis : Disjoint left right := Finset.disjoint_left.mpr (fun x hx hy =>
    (belongsH.mp (subL hx)).2.2 (Finset.mem_filter.mp (subR hy)).2)
  have sub : left∪right ⊆ s := Finset.union_subset (fun x hx => (belongsH.mp (subL hx)).1)
    (fun x hx => (Finset.mem_filter.mp (subR hx)).1)
  have ok : G.IsIndepSet (↑(left∪right : Finset V) : Set V) := by
    intro x hx y hy ne edge
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact indL hx hy ne edge
    · exact across x hx y hy edge
    · exact across y hy x hx edge.symm
    · exact indR hx hy ne edge
  simpa [Finset.card_union_of_disjoint dis] using small _ sub ok
end RamseyFrame
namespace RamseyFrame
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
abbrev GraphCode := List Nat
def Arranged (G : SimpleGraph V) (s : Finset V) (g : GraphCode) :=
  ∃ order : Fin g.length ≃ s, ∀ i j, G.Adj (order i) (order j) ↔ (g.get i).testBit j.val=true
private def number {n : Nat} (f : Fin n → Bool) := (BitVec.ofBoolListLE (List.ofFn f)).toNat
private theorem bounded {n : Nat} (f : Fin n → Bool) : number f < 2^n := by
  simpa [number] using (BitVec.ofBoolListLE (List.ofFn f)).isLt
private theorem value {n : Nat} (f : Fin n → Bool) (i : Fin n) : (number f).testBit i.val=f i := by
  rw [number,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp
def Admits (k d : Nat) (g : GraphCode) (row : Fin d → Nat) :=
  Monotone row ∧
  (∀ j, row j < 2^g.length) ∧
  (∀ j, ∀ u v : Fin g.length, (row j).testBit u.val=true → (row j).testBit v.val=true →
    (g.get u).testBit v.val=false) ∧
  (∀ S : Finset (Fin g.length), ∀ J : Finset (Fin d),
    (∀ a∈S, ∀ b∈S, (g.get a).testBit b.val=false) →
    (∀ a∈S, ∀ j∈J, (row j).testBit a.val=false) → S.card+J.card < k)
theorem attachment [Fintype V] {s : Finset V} {v : V} {k d : Nat} (small : Small G s k)
    (tri : G.CliqueFree 3) (nd : (N G s v).card=d) {g : GraphCode}
    (has : Arranged G (H G s v) g) :
    ∃ (eh : Fin g.length ≃ H G s v) (en : Fin d ≃ N G s v) (row : Fin d → Nat),
      Admits k d g row ∧
      (∀ i j, G.Adj (eh i) (eh j) ↔ (g.get i).testBit j.val=true) ∧
      (∀ j i, G.Adj (en j) (eh i) ↔ (row j).testBit i.val=true) := by
  classical
  obtain ⟨eh,graph⟩ := has
  let orig : Fin d ≃ N G s v := (Finset.equivFinOfCardEq nd).symm
  let raw (j : Fin d) := number (fun i => decide (G.Adj (orig j) (eh i)))
  let sort := Tuple.sort raw
  let en := sort.trans orig
  let row := raw ∘ sort
  have edges (j : Fin d) (i : Fin g.length) : G.Adj (en j) (eh i) ↔ (row j).testBit i.val=true := by
    change _ ↔ (number (fun a => decide (G.Adj (orig (sort j)) (eh a)))).testBit i.val=true
    rw [value,decide_eq_true_eq]; rfl
  refine ⟨eh,en,row,⟨Tuple.monotone_sort raw,fun j => bounded _,?_,?_⟩,graph,edges⟩
  · intro j u w hu hw
    apply Bool.eq_false_iff.mpr
    intro adj
    have uw := (graph u w).mpr adj
    have a := (edges j u).mpr hu
    have b := (edges j w).mpr hw
    have set := neighborsIndependent tri Finset.univ (en j : V)
    exact set (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩) uw.ne uw
  · intro S J indep noEdges
    let hE : Fin g.length ↪ V := eh.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let nE : Fin d ↪ V := en.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hs : S.map hE ⊆ H G s v := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact (eh i).property
    have ns : J.map nE ⊆ N G s v := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact (en i).property
    have left : G.IsIndepSet ((S.map hE : Finset V) : Set V) := by
      intro x hx y hy _ ad
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact Bool.noConfusion ((indep i hi j hj).symm.trans ((graph i j).mp ad))
    have right : G.IsIndepSet ((J.map nE : Finset V) : Set V) := (neighborsIndependent tri s v).mono ns
    have res := obstruction small (S.map hE) (J.map nE) hs ns left right (by
      intro x hx y hy ad
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact Bool.noConfusion ((noEdges i hi j hj).symm.trans ((edges j i).mp ad.symm)))
    simpa using res
end RamseyFrame
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace RamseyNumbers
private abbrev Cover := List (Nat × Nat)
private def val (tab mask : Nat) := (tab >>> (4*mask)) &&& 15
private def further (full r : Nat) (cover : Cover) : Cover :=
  cover.map (fun p => (p.1 &&& (full ^^^ r),p.2+1))
private def viable (k tab : Nat) (cover : Cover) := cover.all (fun p => decide (val tab p.1+p.2 < k))
private def search (k full tab : Nat) (opts : List Nat) : Nat → Nat → Cover → Bool
  | 0,_,_ => true
  | d+1,start,cover => opts.any fun r => decide (start ≤ r) &&
    let ext := further full r cover
    viable k tab ext && search k full tab opts d r (ext++cover)
private def independent (g : RamseyFrame.GraphCode) (m : Nat) : Bool :=
  (List.finRange g.length).all fun i => !(m.testBit i.val) ||
    (List.finRange g.length).all fun j => !(m.testBit j.val && (g.get i).testBit j.val)
private def goodTable (g : RamseyFrame.GraphCode) (tab : Nat) :=
  (List.range (2^g.length)).all fun m => if m=0 then val tab m==0 else
    let i:=m.log2; let t:=m%2^i; let z:=t ^^^ (t &&& g[i]!)
    val tab m == val tab t || val tab m == val tab z + 1
private def undirected (g : RamseyFrame.GraphCode) : Prop :=
  (∀ i : Fin g.length, (g.get i).testBit i.val=false) ∧
  ∀ i j : Fin g.length, (g.get i).testBit j.val=(g.get j).testBit i.val
private abbrev Lower (g : RamseyFrame.GraphCode) (tab : Nat) := ∀ m < 2^g.length, ∃ S : Finset (Fin g.length),
  S.card=val tab m ∧ (∀ i∈S, m.testBit i.val=true) ∧
    (∀ i∈S, ∀ j∈S, (g.get i).testBit j.val=false)
private theorem lowerOf (g : RamseyFrame.GraphCode) (tab : Nat) (simple : undirected g)
    (cert : goodTable g tab=true) : Lower g tab := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro bound
    have step := List.all_eq_true.mp cert m (List.mem_range.mpr bound)
    by_cases mz:m=0
    · subst m
      refine ⟨∅,?_,by simp,by simp⟩
      simpa using (show val tab 0=0 by simpa using step).symm
    · let i : Fin g.length := ⟨m.log2,(Nat.log2_lt mz).mpr bound⟩
      let t := m%2^i.val
      let z := t ^^^ (t &&& g.get i)
      have lt : t < 2^i.val := Nat.mod_lt _ (Nat.two_pow_pos _)
      have lim := (Nat.le_log2 mz).mp (Nat.le_refl m.log2)
      have tm : t < m := lt.trans_le lim
      have zt : z < 2^i.val := Nat.xor_lt_two_pow lt (Nat.and_le_left.trans_lt lt)
      have zm : z < m := zt.trans_le lim
      have relation : val tab m=val tab t ∨ val tab m=val tab z+1 := by
        have ltIndex : m.log2 < g.length := (Nat.log2_lt mz).mpr bound
        simpa [mz,i,t,z,List.getElem?_eq_getElem ltIndex, Bool.or_eq_true] using step
      rcases relation with eq|eq
      · obtain ⟨S,card,inM,ok⟩ := ih t tm (tm.trans bound)
        refine ⟨S,card.trans eq.symm,?_,ok⟩
        intro j hj
        have test := inM j hj
        rw [show t=m%2^i.val from rfl,Nat.testBit_mod_two_pow,Bool.and_eq_true] at test
        exact test.2
      · obtain ⟨S,card,inZ,ok⟩ := ih z zm (zm.trans bound)
        have property (j : Fin g.length) (hj:j∈S) :
            j.val < i.val ∧ m.testBit j.val=true ∧ (g.get i).testBit j.val=false := by
          have bit := inZ j hj
          simp only [z,t,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_mod_two_pow] at bit
          by_cases l:j.val < i.val <;> cases a:m.testBit j.val <;> cases b:g[i.val].testBit j.val <;> simp [l,a,b] at bit ⊢
        have ni : i∉S := fun yes => (Nat.lt_irrefl _) (property i yes).1
        refine ⟨insert i S,?_,?_,?_⟩
        · rw [Finset.card_insert_of_notMem ni,card,eq]
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact Nat.testBit_log2 mz
          · exact (property j hj).2.1
        · intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
          · exact simple.1 _
          · exact (property _ hb).2.2
          · exact (simple.2 ..).trans (property _ ha).2.2
          · exact ok _ ha _ hb

private def CoverOK {d : Nat} (g : RamseyFrame.GraphCode) (row : Fin d → Nat) (pos : Nat) (cover : Cover) :=
  ∀ p∈cover, p.1 < 2^g.length ∧ ∃ J : Finset (Fin d), J.card=p.2 ∧ (∀ j∈J, j.val < pos) ∧
    ∀ i : Fin g.length, p.1.testBit i.val=true → ∀ j∈J, (row j).testBit i.val=false
private theorem nextCover {d : Nat} (g : RamseyFrame.GraphCode) (row : Fin d → Nat) (pos : Fin d) (cover : Cover)
    (ok : CoverOK g row pos.val cover) :
    CoverOK g row (pos.val+1) (further (2^g.length-1) (row pos) cover ++ cover) := by
  classical
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp h
    obtain ⟨bound,J,size,before,bits⟩ := ok orig ho
    have notin : pos∉J := fun h => (Nat.lt_irrefl _) (before pos h)
    refine ⟨Nat.and_le_left.trans_lt bound,insert pos J,by simp [notin,size],?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · omega
      · exact (before j hj).trans (Nat.lt_succ_self _)
    · intro i hi j hj
      simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i.isLt,decide_true,Bool.and_eq_true] at hi
      rcases Finset.mem_insert.mp hj with rfl|hj
      · cases eq : (row j).testBit i.val <;> simp_all
      · exact bits i hi.1 j hj
  · obtain ⟨bound,J,size,before,bits⟩ := ok p h
    exact ⟨bound,J,size,fun j hj => (before j hj).trans (Nat.lt_succ_self _),bits⟩
private theorem stays {d : Nat} (g : RamseyFrame.GraphCode) (k tab : Nat) (row : Fin d → Nat)
    (good : RamseyFrame.Admits k d g row) (table : Lower g tab) (p : Nat) (cover : Cover)
    (ok : CoverOK g row p cover) : viable k tab cover=true := by
  apply List.all_eq_true.mpr
  intro item hi
  obtain ⟨bound,J,card,_,separate⟩ := ok item hi
  obtain ⟨S,size,bits,ind⟩ := table item.1 bound
  have less := good.2.2.2 S J ind (fun i hi j hj => separate i (bits i hi) j hj)
  simpa [size,card] using less
private theorem reach {d : Nat} (g : RamseyFrame.GraphCode) (k tab : Nat) (opts : List Nat) (row : Fin d → Nat)
    (good : RamseyFrame.Admits k d g row) (table : Lower g tab) (member : ∀ j,row j∈opts)
    (rem pos start : Nat) (cover : Cover) (len : pos+rem=d)
    (ordered : ∀ j : Fin d, pos ≤ j.val → start ≤ row j) (ok : CoverOK g row pos cover) :
    search k (2^g.length-1) tab opts rem start cover=true := by
  induction rem generalizing pos start cover with
  | zero => rfl
  | succ r ih =>
    let j : Fin d := ⟨pos,by omega⟩
    let ext := further (2^g.length-1) (row j) cover
    have both := nextCover g row j cover ok
    have left : CoverOK g row (pos+1) ext := fun p hp => both p (List.mem_append_left _ hp)
    rw [search]
    apply List.any_eq_true.mpr
    refine ⟨row j,member j,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ordered j (by rfl)),?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨stays g k tab row good table (pos+1) ext left,?_⟩
    exact ih (pos+1) (row j) (ext++cover) (by omega) (fun v hv => good.1 (show j ≤ v by change pos ≤ v.val; omega)) both
private theorem initCover {d : Nat} (g : RamseyFrame.GraphCode) (row : Fin d → Nat) :
    CoverOK g row 0 [(2^g.length-1,0)] := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨by have := Nat.two_pow_pos g.length; dsimp; omega,∅,by simp,by simp,by simp⟩
private theorem exclude {d : Nat} (g : RamseyFrame.GraphCode) (k tab : Nat) (opts : List Nat)
    (simple : undirected g) (cert : goodTable g tab=true)
    (complete : ∀ m : Fin (2^g.length), independent g m.val=true → m.val∈opts)
    (no : search k (2^g.length-1) tab opts d 0 [(2^g.length-1,0)]=false) :
    ¬∃ row : Fin d → Nat, RamseyFrame.Admits k d g row := by
  rintro ⟨row,good⟩
  have member (j : Fin d) := complete ⟨row j,good.2.1 j⟩ (by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h:(row j).testBit i.val=true
    · simp only [h,Bool.not_true,Bool.false_or,List.all_eq_true]
      intro t _
      cases e : (row j).testBit t.val with
      | false => rfl
      | true => simp only [Bool.true_and,Bool.not_eq_true']
                exact good.2.2.1 j i t h e
    · simp [h])
  have yes := reach g k tab opts row good (lowerOf g tab simple cert) member d 0 0 _ (by omega)
    (fun _ _ => Nat.zero_le _) (initCover g row)
  rw [no] at yes; contradiction
private def deviation (k full tab : Nat) (opts : List Nat) (layouts : List (List Nat)) : Nat → Nat → Cover → List Nat → Bool
  | 0,_,_,prefixRows => !(layouts.contains prefixRows)
  | d+1,start,cover,prefixRows => opts.any fun r => decide (start ≤ r) &&
    let ext := further full r cover
    viable k tab ext && deviation k full tab opts layouts d r (ext++cover) (prefixRows++[r])
private theorem detect {d : Nat} (g : RamseyFrame.GraphCode) (k tab : Nat) (opts : List Nat) (row : Fin d → Nat)
    (good : RamseyFrame.Admits k d g row) (table : Lower g tab) (member : ∀ j,row j∈opts)
    (layouts : List (List Nat)) (outside : List.ofFn row ∉ layouts) (rem pos start : Nat) (cover : Cover) (len : pos+rem=d)
    (ordered : ∀ j : Fin d, pos ≤ j.val → start ≤ row j) (ok : CoverOK g row pos cover) :
    deviation k (2^g.length-1) tab opts layouts rem start cover ((List.ofFn row).take pos)=true := by
  induction rem generalizing pos start cover with
  | zero =>
    have eq : pos = d := by omega
    simp [deviation,eq,List.take_of_length_le (show (List.ofFn row).length ≤ d by simp),outside]
  | succ r ih =>
    let j : Fin d := ⟨pos,by omega⟩
    let ext := further (2^g.length-1) (row j) cover
    have both := nextCover g row j cover ok
    have left : CoverOK g row (pos+1) ext := fun p hp => both p (List.mem_append_left _ hp)
    rw [deviation]
    apply List.any_eq_true.mpr
    refine ⟨row j,member j,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ordered j (by rfl)),?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨stays g k tab row good table (pos+1) ext left,?_⟩
    have step : (List.ofFn row).take (pos+1) = (List.ofFn row).take pos ++ [row j] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [j]
    rw [← step]
    exact ih (pos+1) (row j) (ext++cover) (by omega) (fun v hv => good.1 (show j ≤ v by change pos ≤ v.val; omega)) both
private theorem lists {d : Nat} (g : RamseyFrame.GraphCode) (k tab : Nat) (opts : List Nat)
    (simple : undirected g) (cert : goodTable g tab=true)
    (complete : ∀ m : Fin (2^g.length), independent g m.val=true → m.val∈opts)
    (layouts : List (List Nat))
    (no : deviation k (2^g.length-1) tab opts layouts d 0 [(2^g.length-1,0)] []=false) :
    ∀ row : Fin d → Nat, RamseyFrame.Admits k d g row → List.ofFn row ∈ layouts := by
  intro row good
  by_contra outside
  have member (j : Fin d) := complete ⟨row j,good.2.1 j⟩ (by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h:(row j).testBit i.val=true
    · simp only [h,Bool.not_true,Bool.false_or,List.all_eq_true]
      intro t _
      cases e : (row j).testBit t.val with
      | false => rfl
      | true => simp only [Bool.true_and,Bool.not_eq_true']
                exact good.2.2.1 j i t h e
    · simp [h])
  have yes := detect g k tab opts row good (lowerOf g tab simple cert) member layouts outside d 0 0 _ (by omega)
    (fun _ _ => Nat.zero_le _) (initCover g row)
  simp [no] at yes

end RamseyNumbers
namespace RamseyFrame
open SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
def wire (g rows : List Nat) (x y : Nat) : Bool :=
  if x < g.length then
    if y < g.length then g[x]!.testBit y else if y < g.length+rows.length then rows[y-g.length]!.testBit x else false
  else if x < g.length+rows.length then
    if y < g.length then rows[x-g.length]!.testBit y else decide (g.length+rows.length ≤ y)
  else decide (g.length ≤ y ∧ y < g.length+rows.length)
def Layout (G : SimpleGraph V) (s : Finset V) (g rows : List Nat) :=
  ∃ label : Fin (g.length+rows.length+1) ≃ s, ∀ i j, G.Adj (label i) (label j) ↔ wire g rows i.val j.val=true
theorem layout {s : Finset V} {v : V} (hv : v∈s) {d : Nat} {g : GraphCode} (tri : G.CliqueFree 3)
    (eh : Fin g.length ≃ H G s v) (en : Fin d ≃ N G s v) (row : Fin d → Nat)
    (graph : ∀ i j, G.Adj (eh i) (eh j) ↔ (g.get i).testBit j.val=true)
    (edges : ∀ j i, G.Adj (en j) (eh i) ↔ (row j).testBit i.val=true) : Layout G s g (List.ofFn row) := by
  classical
  let h := g.length
  let label (i : Fin (h+d+1)) : s :=
    if a : i.val < h then
      ⟨eh ⟨i.val,a⟩,(belongsH.mp (eh ⟨i.val,a⟩).property).1⟩
    else if b : i.val < h+d then
      ⟨en ⟨i.val-h,by omega⟩,(Finset.mem_filter.mp (en ⟨i.val-h,by omega⟩).property).1⟩
    else ⟨v,hv⟩
  have onto : Function.Surjective label := by
    intro z
    by_cases center : z.val=v
    · refine ⟨⟨h+d,by omega⟩,Subtype.ext ?_⟩
      simp [label,center]
    by_cases edge : G.Adj v z
    · let j := en.symm ⟨z,Finset.mem_filter.mpr ⟨z.property,edge⟩⟩
      have lim := j.isLt
      refine ⟨⟨h+j.val,by omega⟩,Subtype.ext ?_⟩
      simp [label,show h+j.val < h+d by omega,j]
    · let i := eh.symm ⟨z,belongsH.mpr ⟨z.property,center,edge⟩⟩
      have lim := i.isLt
      refine ⟨⟨i.val,by omega⟩,Subtype.ext ?_⟩
      simp [label,show i.val < h from i.isLt,i]
  have cardH : (H G s v).card = h := by simpa [h] using (Fintype.card_congr eh).symm
  have cardN : (N G s v).card = d := by simpa using (Fintype.card_congr en).symm
  have card := sizes (G:=G) hv
  let e := Equiv.ofBijective label ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by simp; omega⟩)
  have nn (i j : Fin d) : ¬G.Adj (en i) (en j) := fun edge =>
    neighborsIndependent tri s v (en i).property (en j).property edge.ne edge
  have nh (i : Fin g.length) : ¬G.Adj v (eh i) := (belongsH.mp (eh i).property).2.2
  have vn (j : Fin d) : G.Adj v (en j) := (Finset.mem_filter.mp (en j).property).2
  unfold Layout
  rw [List.length_ofFn]
  refine ⟨e,?_⟩
  intro i j
  change G.Adj (label i) (label j) ↔ _
  by_cases xi : i.val < h <;> by_cases yj : j.val < h
  · simpa [wire,label,h,xi,yj,List.getElem?_eq_getElem] using graph ⟨i,xi⟩ ⟨j,yj⟩
  · by_cases mid : j.val < h+d
    · simpa [wire,label,h,xi,yj,mid,show j.val-g.length < d by dsimp [h] at mid; omega,List.getElem?_eq_getElem,SimpleGraph.adj_comm] using edges ⟨j.val-h,by omega⟩ ⟨i,xi⟩
    · simp [wire,label,h,xi,yj,mid,SimpleGraph.adj_comm,nh]
  · by_cases mid : i.val < h+d
    · simpa [wire,label,h,xi,yj,mid,show i.val-g.length < d by dsimp [h] at mid; omega,List.getElem?_eq_getElem] using edges ⟨i.val-h,by omega⟩ ⟨j,yj⟩
    · simp [wire,label,h,xi,yj,mid,nh]
  · by_cases im : i.val < h+d <;> by_cases jm : j.val < h+d
    · simp [wire,label,h,xi,yj,im,jm,nn]
    · simp [wire,label,h,xi,yj,im,jm,SimpleGraph.adj_comm,vn,show g.length+d ≤ j.val from Nat.le_of_not_gt jm]
    · simp [wire,label,h,xi,yj,im,jm,vn,show g.length ≤ j.val from Nat.le_of_not_gt yj]
    · simp [wire,label,h,xi,yj,im,jm]
end RamseyFrame
namespace RamseyFrame
open SimpleGraph
def Fits (g rows dest p : List Nat) : Prop :=
  dest.length=g.length+rows.length+1 ∧ (∀ i : Fin dest.length, p[i.val]! < g.length+rows.length+1) ∧
  (∀ i j : Fin dest.length, p[i.val]! = p[j.val]! → i=j) ∧
  ∀ i j : Fin dest.length, wire g rows p[i.val]! p[j.val]! = (dest.get i).testBit j.val
instance (g rows dest p : List Nat) : Decidable (Fits g rows dest p) := by unfold Fits; infer_instance
theorem arrange {V : Type} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
    {g rows dest p : List Nat} (raw : Layout G s g rows) (fit : Fits g rows dest p) : Arranged G s dest := by
  obtain ⟨e,graph⟩ := raw
  let order (i : Fin dest.length) : Fin (g.length+rows.length+1) := ⟨p[i.val]!,fit.2.1 i⟩
  have one : Function.Injective order := fun i j eq => fit.2.2.1 i j (congrArg Fin.val eq)
  let perm := Equiv.ofBijective order ((Fintype.bijective_iff_injective_and_card _).mpr ⟨one,by simpa using fit.1⟩)
  refine ⟨perm.trans e,fun i j => ?_⟩
  exact (graph (order i) (order j)).trans (by rw [← fit.2.2.2 i j])
end RamseyFrame
namespace RamseyFrame
open SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
def limit : Nat → Nat
 | 0 => 0
 | j+1 => limit j+(j+2)
theorem boundedSize (tri : G.CliqueFree 3) (k : Nat) (s : Finset V) (sm : Small G s (k+1)) : s.card ≤ limit k := by
  induction k generalizing s with
  | zero =>
    by_contra no
    have pos : 0 < s.card := by unfold limit at no; omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    have res := sm {v} (Finset.singleton_subset_iff.mpr hv) (by
      intro a ha b hb ne
      have A : a=v := by simpa using ha
      have B : b=v := by simpa using hb
      exact False.elim (ne (A.trans B.symm)))
    simp at res
  | succ k ih =>
    by_cases zero : s.card=0
    · simp [zero]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.zero_lt_of_ne_zero zero)
    have deg := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
    have hl := ih (H G s v) (nonneighborsSmall hv sm)
    have all := sizes (G:=G) hv
    rw [limit]
    omega
def Classified (G : SimpleGraph V) (s : Finset V) (codes : List GraphCode) :=
  ∃ g∈codes, Arranged G s g
theorem emptyArranged {s : Finset V} (h : s.card=0) : Arranged G s [] := by
  refine ⟨(Finset.equivFinOfCardEq h).symm,fun i => Fin.elim0 i⟩
abbrev Entry := List Nat × Nat × List Nat
def valid (g : List Nat) (dest : List GraphCode) (e : Entry) : Bool :=
  decide (e.2.1 < dest.length) && decide (Fits g e.1 dest[e.2.1]! e.2.2)
theorem certify {s : Finset V} {g rows : List Nat} {dest : List GraphCode} {entries : List Entry}
    (all : entries.all (valid g dest)=true) (raw : Layout G s g rows)
    (mem : rows∈entries.map Prod.fst) : Classified G s dest := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  obtain ⟨bound,fit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e he)
  have lim := of_decide_eq_true bound
  refine ⟨dest[e.2.1]!,by simpa [List.getElem?_eq_getElem lim] using (List.getElem_mem (l:=dest) (i:=e.2.1) lim),?_⟩
  exact arrange (eq.symm ▸ raw : Layout G s g e.1) (of_decide_eq_true fit)
end RamseyFrame

namespace RamseyFrame
open SimpleGraph
def mass (n r : Nat) : Nat := (Finset.univ.filter (fun i : Fin n => r.testBit i.val=true)).card
theorem rowDegree {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} {v : V} {d : Nat} {g : GraphCode} (tri : G.CliqueFree 3)
    (eh : Fin g.length ≃ H G s v) (en : Fin d ≃ N G s v) (row : Fin d → Nat)
    (edges : ∀ j i, G.Adj (en j) (eh i) ↔ (row j).testBit i.val=true) (j : Fin d) :
    (N G s (en j : V)).card ≤ mass g.length (row j)+1 := by
  classical
  let idx : Finset (Fin g.length) := Finset.univ.filter (fun i => (row j).testBit i.val=true)
  let emb : Fin g.length ↪ V := eh.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have sub : N G s (en j : V) ⊆ insert v (idx.map emb) := by
    intro x hx
    obtain ⟨xs,edge⟩ := Finset.mem_filter.mp hx
    by_cases center : x=v
    · simp [center]
    apply Finset.mem_insert_of_mem
    have across : ¬G.Adj v x := by
      intro vx
      exact neighborsIndependent tri s v (en j).property (Finset.mem_filter.mpr ⟨xs,vx⟩) edge.ne edge
    let xh : H G s v := ⟨x,belongsH.mpr ⟨xs,center,across⟩⟩
    let i := eh.symm xh
    have xi : (eh i : V)=x := by simp [i,xh]
    refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edges j i).mp (xi.symm ▸ edge)⟩,?_⟩
    exact xi
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  simpa [mass,idx] using bound
end RamseyFrame

open RamseyFrame
namespace RamseyNumbers
private theorem excludeMin (g : RamseyFrame.GraphCode) (k tab : Nat) (opts : List Nat)
    (simple : undirected g) (cert : goodTable g tab=true)
    (complete : ∀ m : Fin (2^g.length), independent g m.val=true → m.val∈opts)
    (narrow : List Nat) (d : Nat) (eq : (opts.filter (fun m => decide (d ≤ RamseyFrame.mass g.length m + 1))) = narrow)
    (no : search k (2^g.length-1) tab narrow d 0 [(2^g.length-1,0)]=false)
    (row : Fin d → Nat) (good : RamseyFrame.Admits k d g row) (minRows : ∀ j,d ≤ RamseyFrame.mass g.length (row j)+1) : False := by
  have member (j : Fin d) := complete ⟨row j,good.2.1 j⟩ (by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h:(row j).testBit i.val=true
    · simp only [h,Bool.not_true,Bool.false_or,List.all_eq_true]
      intro t _
      cases e : (row j).testBit t.val with
      | false => rfl
      | true => simp only [Bool.true_and,Bool.not_eq_true']
                exact good.2.2.1 j i t h e
    · simp [h])
  have pass (j : Fin d) : row j∈narrow := eq ▸ List.mem_filter.mpr ⟨member j,decide_eq_true (minRows j)⟩
  have yes := reach g k tab narrow row good (lowerOf g tab simple cert) pass d 0 0 _ (by omega) (fun _ _ => Nat.zero_le _) (initCover g row)
  simp [no] at yes
private def code0 : GraphCode := []
private def tcode0 := 0x0
private def ocode0 : List Nat := [0]
private def code1 : GraphCode := [0]
private def tcode1 := 0x10
private def ocode1 : List Nat := [0,1]
private def code2 : GraphCode := [2,1]
private def tcode2 := 0x1110
private def ocode2 : List Nat := [0,1,2]
private def code3 : GraphCode := [0,4,2]
private def tcode3 := 0x21212110
private def ocode3 : List Nat := [0,1,2,3,4,5]
private def code4 : GraphCode := [4,4,3]
private def tcode4 := 0x21112110
private def ocode4 : List Nat := [0,1,2,3,4]
private def code5 : GraphCode := [8,4,2,1]
private def tcode5 := 0x2222221121212110
private def ocode5 : List Nat := [0,1,2,3,4,5,8,10,12]
private def code6 : GraphCode := [8,4,10,5]
private def tcode6 := 0x2221221121212110
private def ocode6 : List Nat := [0,1,2,3,4,5,8,10]
private def code7 : GraphCode := [12,12,3,3]
private def tcode7 := 0x2222211121112110
private def ocode7 : List Nat := [0,1,2,3,4,8,12]
private def code8 : GraphCode := [24,20,10,5,3]
private def tcode8 := 0x22222222222221112221221121212110
private def ocode8 : List Nat := [0,1,2,3,4,5,8,10,16,20,24]
private def code9 : GraphCode := [2,1,96,80,40,20,12]
private def tcode9 := 0x33323332333233323332333233323332333233323332333233322221222122213332333233322221333233322221222133322221333222213332222122211110
private def ocode9 : List Nat := [0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,22,32,33,34,40,41,42,64,65,66,80,81,82,96,97,98]
private def code10 : GraphCode := [32,80,72,20,10,65,38]
private def tcode10 := 0x33333332333332323332333233222221323232323232323232323232322121213333332233332222332233223322221132323221323221213221322132212110
private def ocode10 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,36,38,40,42,48,52,64,65,72,73,80,81]
private def code11 : GraphCode := [64,48,40,20,74,70,49]
private def tcode11 := 0x33323332333232323332333233222221333233223332222133223322332222113232323232323232323232323221212132323221323221213221322132212110
private def ocode11 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,33,40,41,48,49,64,66,68,70,72,74]
private def code12 : GraphCode := [80,48,72,36,3,74,37]
private def tcode12 := 0x33333333333322223332332232322221333333333222222233223322322122113333322233332222323232213232212132223222322221113221322132212110
private def ocode12 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,20,24,32,33,36,37,48,52,64,66,72,74,80,88]
private def code13 : GraphCode := [96,20,10,100,98,25,25]
private def tcode13 := 0x33333332333333223333332233333322323232323232222132223221222222113232323232322221322232212222221132323232323221213221322121212110
private def ocode13 : List Nat := [0,1,2,3,4,5,8,9,10,11,16,17,20,21,24,25,32,34,36,64,66,68,96,98,100]
private def code14 : GraphCode := [96,80,40,20,10,5,3]
private def tcode14 := 0x33333333333333333333333332222222333332223333222232223222322221113332332232322222332233223221221132323221323221213221322132212110
private def ocode14 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,40,42,48,64,68,72,80,84,96,104,112]
private def code15 : GraphCode := [96,80,40,84,42,21,11]
private def tcode15 := 0x33333322333322223322332232222222333332223333222232223221322221113332332232322221332233223221221132323221323221213221322132212110
private def ocode15 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,40,42,64,68,80,84,96]
private def code16 : GraphCode := [96,80,72,36,34,25,7]
private def tcode16 := 0x33333333333222223322322233222222333333333232222232223222322121113332323233322221332232213322221132323232323221213221322132212110
private def ocode16 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,64,72,80,88,96]
private def code17 : GraphCode := [96,88,88,38,38,25,7]
private def tcode17 := 0x33333333332222223322222233222222333333333222222232222222322121113332323233222221332222213322221132323232322121213221212132212110
private def ocode17 : List Nat := [0,1,2,3,4,5,6,7,8,9,16,17,24,25,32,34,36,38,64,72,80,88,96]
private def code18 : GraphCode := [136,68,34,17,104,148,146,97]
private def tcode18 := 0x3333333333333332333333333232323233333322333333223333332232322221333333223333332233333322322232213333332233333322333333222222221133333333323232323333333332323232333332223232322133332222323221213332332232323221332233223221322132323221323232212222221121212110
private def ocode18 : List Nat := [0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,32,33,34,35,40,42,64,65,68,69,72,76,96,97,104,128,130,132,136,138,140,144,146,148]
private def code19 : GraphCode := [192,48,168,84,138,70,41,21]
private def tcode19 := 0x3333333333333332333333333322332233333322333333223322332233223322333333333232323233333333322222223332332232322221332233223221221133333232333332323332323233222221333332223333222233223221332222113232323232323232323232323221212132323221323221213221322132212110
private def ocode19 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,33,40,41,48,49,64,66,68,70,80,84,128,130,136,138,160,168,192,194]
private def code20 : GraphCode := [224,208,168,84,42,21,11,7]
private def tcode20 := 0x3333333333333333333333333333333333333333333333333222322232222222333333333232222233333333322222223232322232322222322232223221211133333322333322223322332232222222333332223333222232223221322221113332332232322221332233223221221132323221323221213221322132212110
private def ocode20 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,32,34,40,42,64,68,80,84,96,128,136,144,160,168,192,208,224]
private def code21 : GraphCode := [2178,1089,656,608,2084,1048,266,261,3264,3084,802,785]
private def tcode21 := 0x4444444444444444444444444444444444444444444444444444444444444444444444444443444344444444444344434444444444434443444444443333333344444443444444434444444344444443444444434444444344443333444433334444444344434443444444434443444344444443444344434444333333333332444444444444444444444444444444444444444444444444444444444444444444444444443344334444444444334433444444444433443344444444333333334444434344444343444443434444434344444343444443434444333344443333444443434433333244443333443333324444434333333332444433333333222244444444444444444444444444444444444444444444444444444444444444444444444444434433444444444443443344444444333333334444444433333333444444434444434344443333444433334444444344444343444433334444333344444443444333324444333344433332444444433333333244443333333322224444444444444444444444444444444444444444444444444444444444444444444444444433443344444444443344334444444433333333444444443333333344444343444443434444333344443333444443434444434344443333444433334444434344333332444433334433332244444343333332324444333333332222444444444444444444444444444444444444444444444444444344333333333344434443444344434443444344434443444344434443444344434433333233324444444344444443444444434444444344434443444344434443333233333332444344434443444344434443444344434443444344434443444333323332333244444444444444444444444444444444444444444444444444334433333333334433443344334433443344334433443344334433443344334433443333223322444443434444434344444343444443434443434343434343443333323333323244333332443333324433333244333332443333323332333244333322332222214444444444444444444444444444444444434443333333334443443333333333444344434443443344434433444344334443444333323332444344333332332244444443444433334444333344443333444344433333333244433332333322224443444344433332444333324443333244434443333233324443333233322221444444444444444444444444444444444433443333333333443344333333333344334433443344334433443344334433443344333322332244334433332233224444333344443333444433334444333344333332333332324433332233332222443333324433332244333322443333224433333233222221443333223322221144444444444444444444444444444444444444444444444444433333434333334444444444434443444344434443444344444444444344434443333333323332444344434443444344434443444344434443444344434443444333324343333244434443444344434443444344434443444344434443444344433332333233324444444444444444444444444444444444444444444444444343333343433333444444444433443344434433443344334444444444334433434333333332332243434343434343434343434343434343434343434343434343433232434332324343434333323332434333323332333243434343333233324343323232322221444444444444444444433333444333334444444444444444444333334343333344444444444333334443333344433332444444443333333344433333333222224443444344434343444333324443333244434443434343434443333243433232444344434443333244433332444333324443444333323332444333323332222144444444444444444343333343433333444444444444444443433333434333334444444433333333434333333332332244444444333333334343333332322222434343434343434343433232434332324343434343434343434332324343323243434343333232324343323233322221434343433232323243433232323221214444444444444444444444444444444444444444444444444443333333333333444344434443444344434443444344434443444344434443444333323332333244434443444344434443444344434443444344434443444344433332333233324443444344434443444344434443444344434443444344434443333233323332444444444444444444444444444444444444444444444444333333333333333344334433443344334433443344334433443344334433443333323322332233224343434343434343434343434343434343434343434343433332323232323232333233323332333233323332333233323332333233323332333222212221222144434443444333334443333344433333444344433333333344433332333222224443444344433332444333324443333244434443333233324443333233322221444344434443333244433332444333324443444333323332444333323332222144434443444333324443333244433332444344433332333244433332333222214443443343433333434333334343333344334433333333333332332232322222443344333332332233323322333233224433443333223322333233222221221143433332434332324343323243433232333233323232323233322221323221213332333233322221333222213332222133323332222122213332222122211110
private def ocode21 : List Nat := [0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,24,25,26,32,33,34,36,37,38,64,65,68,69,80,81,96,97,100,101,128,130,136,138,144,146,152,154,160,162,192,208,224,256,257,258,260,261,262,264,265,266,268,269,270,272,273,274,280,281,282,288,289,290,292,293,294,512,513,514,528,529,530,544,545,546,576,577,592,593,608,609,640,642,656,658,672,674,704,720,736,768,769,770,784,785,786,800,801,802,1024,1025,1028,1029,1032,1033,1036,1037,1040,1041,1048,1049,1088,1089,1092,1093,1104,1105,1152,1160,1168,1176,1216,1232,2048,2050,2052,2054,2056,2058,2060,2062,2080,2082,2084,2086,2112,2116,2144,2148,2176,2178,2184,2186,2208,2210,2240,2272,3072,3076,3080,3084,3136,3140,3200,3208,3264]
private def code22 : GraphCode := [2562,1281,2184,1092,3840,3264,808,804,210,209,58,53]
private def tcode22 := 0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444434443444333334433443344333333444344433333333344334433333333334443444344433333444344334443333344434433444333334443443343433333444344434443333344334433443333334433443333333333443344333333333344444444444444444444444444444444444444444444444444444444444444444443444344433333444344434343333344434443434333334443443343433333444344434443333343434343434333334443333344433333434333334343333344434443444333334343434343433333434333334343333343433333434333334444444444444444444444444444444444444444444444444444444444444444444344434443333344334433333333334443444333333333443344333333333344434443444333334343333343433333444333334443333343433333434333334443444344433332333233323332222233323332333222223332332232322222444444444444444344444444444444334444444444434443444444444433443344444444444433334444444444443333444444443333333344444444333333334444444444443333444444444444333344444444444333334444444433333333444444444444333344444444444433334444444433333333444444443333333344434443444344434433443344334433444344434443444344334433443344334443444344433332443344334433332244434443333233324433443333223322444344434443333244334433443333224443443344433332443344333332332244434443444333324433443344333322443344333332332244334433332233224443444344434443444344434443443344434443444344434433443344334433444344434443333244434443434333324443444333323332443344333332332244434443444333324343434343433332444333334443333233333333333233224443444344433332434343434343323233333333333222223333333332322222444344434443444344334433443344334443444344434443443344334433443344434443444333324433443333323322444344433332333244334433332233224443444344433332333233323332332244433332444333323332332233323322444344434443333233323332333222213332333233322221332233222221221144444444444444434444444444444343444444434444444344444343444443434444444444443333444444444444333344444443444433334444333344443333444444444444333344444444444433334444333344443333444433334444333344444444444433334444444444443333444433334444333344443333444433334443444344434443444344434443434344434443444344434343434343434343444344434443333244334433443333324443444333333332333333323333323244434443444333324443443344433332444333324443333243433332434332324443444344433332443344334433332233333332333322223333332233332222444344434443444343434343434343434443444344434443434343434343434344434443444333324343434343433232444344434343333243433332434332324443444344433332434343434343323244433332444333324343323243433232444344434443333243434343434332324343333243433232434332324343323244434443444344434343434343434343444344434443444343434343434343434443444344433332333233323332323244434443333233323332333232323232444344434443333243433332434332324443333244433332434332324343323244434443444333323332333233322221333233323332222132322221323221214444444444444443444444444444333344434443444344433333333333333332444444444444333344444444444433334443444333333332333333333333222244444444444433334444444444443333444333334443333233333333333322224444444444443333444444444444333333333333333322223333333333332222444344434443444344334433443333324443444344434443333233323332333244434443444333324433443344333322444344433332333233323332332222214443444344433332443344334433332244433332444333323332332233322221444344434443333244334433443333223332333233322221332233223322221144434443444344434343434343433332444344434443444333323332333233324443444344433332434343434343323244434443333233323332333232322221444344434443333243434343434332324443333244433332333232323332222144434443444333324343434343433232333233323332222132323232323221214443444344434443333233323332333244434443444344433332333233323332444344434443333233323332333222214443444333323332333233322221222144434443444333323332333233322221444333324443333233322221333222214443444344433332333233323332222133323332333222212221222122211110
private def ocode22 : List Nat := [0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26,32,33,34,36,37,38,40,41,42,48,49,50,52,53,54,56,57,58,64,65,66,68,69,70,80,81,82,84,85,86,128,129,130,136,137,138,144,145,146,152,153,154,192,193,194,208,209,210,256,257,260,261,264,265,288,289,292,293,296,297,512,514,516,518,520,522,544,546,548,550,552,554,768,772,776,800,804,808,1024,1025,1028,1029,1088,1089,1092,1093,1152,1153,1216,1217,1280,1281,1284,1285,1536,1540,1792,1796,2048,2050,2056,2058,2112,2114,2176,2178,2184,2186,2240,2242,2304,2312,2560,2562,2568,2570,2816,2824,3072,3136,3200,3264,3328,3584,3840]
private def code23 : GraphCode := [2592,1296,1120,2192,522,261,2820,1800,226,209,2182,1097]
private def tcode23 := 0x4444444444444444444444444444443344444444444443434444444444444333444444444444444444444444444444334444444444444343444444444444333344444444444444444444444444444433444444444444434344444444444433334444444444444443444444444444443344444444444443434444444444443333444444444444444444444444443344334444434344444343444343434433433244444444444444444444444444334433444433334444333344333333443333224444444444444444444444444433443344434343444343434443434344333332444444444433443344444444443344334433333344333332443333334433332244444444444444444444444444334433444443434444434344434343443343324444444444444444444344434433443344444343444443434443434344333332444444444444444444444444333333334444434344444343434343433333323244444343444443434343434333333332444443434444434343434343333332324444444444444444444444444433443344444343444443434443434344334332444444444444444444334433443344334444333344443333443333324433332244444444444444444444444433333333434343434343434343434343333232324333333333333333433333333322332243333232333332324332323233222221444444444444444444444433444444334444434344444343444443334444433344444444444444444444443344444433444433334444333344443333444433334444443344444433444444334444443344444333444433334444433344443333444444334444443344444433444444334444333344443333444433334444333344444444444444444433443344334433444443434444434344334332443343324444444444444444443344334433443344443333444433334433332244333322443344334433443344334433443344334433433244333332443343324433332244334433443344334433443344334433443333224433332244333322443333224444444444444444444344334433443344444343444443434443433244334332444444444444444444434433443344334444333344443333444333324433332244444433444433334443443333333322444443334444333343434332333332224444333344443333434333323333332244443333444433334343323233332222444444444444444444334433443344334444434344444343443343324433433244444444444444444433443344334433444433334444333344333322443333224433443333333333443344333322332243334332333332324332433233223221433333333333333343323322332233224333322233332222433232213322221144444444444444444444444444334433444444444343434344444444433343334444444443434343444444444333333344444444434343434444444443333333444444444444444444444444333333334444444443434343444444443333333344444444434343434444444433333333444444444343434344444444333333334444444444444444444444444433443344434343434343434443434343324332444444444343333344444444433333334443333343433232443333334332322244444444444444444444444433333333444343434343434344434343333232324444444433333333444444443333333344333333333232324433333333222222444444444444444444444444443344334343434343434343434343434332433243434343434343434343434343323332434343434343434343434343433232324444444444444444444444443333333343434343434343434343434332323232434343434343434343434343323232324343434343434343434343433232323244444444444444444444444444334433434343434343434343434343433243324343333343433333433333334332332243433232434332324332323243323221444444444444444444444444333333334343434343434343434343433232323243333333333333334333333332222222433232323232323243323232322121214444444444444444444444334433443344444343434343434444433343334332444444334343333344444433433333224444333343433232444433334333322244444433434333334444443333333322444443334343323244444333333332224444443343433332444444333333332244443333434332324444333333332222444444444444444444334433443344334443434343434343443343324332433244434433434333334433443343323322444333324343323244333322433232214433443333333333443344333322332244334332333232324433433233223221443344333332332244334433332233224433332233322221443333223322221144444444444444444443443344334433434343434343434343434332433243324343333343433333434333324332332243433232434332324343323243323221444344334343333344434433333233224343433243433232434343323232322143433332434332324343333232322221434332324343323243433232323221214444444444444444443344334433443343434343434343434332433243324332434333334343333343323322433233224343323243433232433232214332322144334433333333334433443333223322433243323232323243324332322132214332332232322222433233223221221143323221323221214332322132212110
private def ocode23 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20,21,32,34,40,42,48,64,65,66,67,72,73,74,75,80,81,96,98,104,106,112,128,129,130,131,132,133,134,135,144,145,148,149,160,162,176,192,193,194,195,208,209,224,226,240,256,257,260,261,264,265,268,269,272,273,276,277,512,514,516,518,520,522,524,526,544,546,552,554,768,772,776,780,1024,1025,1032,1033,1040,1041,1056,1064,1072,1088,1089,1096,1097,1104,1105,1120,1128,1136,1280,1281,1288,1289,1296,1297,1536,1544,1568,1576,1792,1800,2048,2050,2052,2054,2064,2068,2080,2082,2096,2176,2178,2180,2182,2192,2196,2208,2210,2224,2304,2308,2320,2324,2560,2562,2564,2566,2592,2594,2816,2820]
private def code24 : GraphCode := [2688,1344,3600,3360,420,600,2210,1105,538,293,142,77]
private def tcode24 := 0x4444444444444444444444444444444444444444444444444443444344434443444444444444444444444444444444444444444444444444443344334433443344444444444444444444444444444444444444444444444443434343434343434444444444444444444444444444444444444444444444444333333333333333444444444444444444434433443344334444444444444444444344334433443344444444444444444433443344334433444444444444444444334433443344334444444444444444434333334333333344444444444444444343333333333333444444444444444443333333433333334444444444444444433333333333333344444444444444444444444444444444444343434343434344434343434343434444444444444444444444444444444444334333333333334433333333333333444444444444444444444444444444444343434343434343434343434343434344444444444444444444444444444444433343333333333343333333333333334443444344434443444344334433443344434343434343434443333233323332443344334433443344334433443344334433433333333333443333223322332243434343434343434343333343333333434343434343434343433232323232324333433343333333433333334333333343334333333333334332322232222222444444444444444444444444444444444444444444434433444344334443443344444444444444444444444444444444443344334433443344334433443344334444444444434433434333334343333344444444444344334343333343433332444344334443443343433333434333334433443344334433433233223332332244444444443344334443443344334433444444444433443344434433443344334433443344334433443344334433443344334433443344334433443344334433444444444433443343433333433233224444444444334433434333333332332244334433443344334332332243323322443344334433443343323322332233224444444444444444444444444444444444434343434333334443333343433333444444444444444444444444444444444433433333333333443333333333333343434343434333334343333343433333434343434343333243433232434332324343433343433333434333334343333343324332333233224332322232322222444344434433443344434433443344334443434333323332444333323332332244334433443344334433443344334433443343323322332244333322332233224343434343323332434333324332332243434343333233324343323232322221433243324332332243323322433233224332433233223322433232213221221144444444444444444444444344444343444444444444444444434443434343434444444344444343444444434444434344334433333333334433443333333332444444444444444443434343434343434444444444444444434343434343434344434443434343434343434343434343443344333333333343323332323232324444444444444444444344334433333344444444444444444443443333333333443344334433333344334433443333324433443333333333443344333322332244444444444444444343333343333333444444444444444443433333333333334433443343333333433233324332323244334433333333334332332232222222444443434444434344444343444443434443434343434343444343434343434344444343444443434444434344444343443343323333323244333332333332324343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434332433232323232433232323232323244434343444343434443333244333332444343434343434344433332333232324433433244333332443333324433333244334332333232324433332233222221434343434343434343433232433232324343434343434343434332323232323243324332433232324332323243323232433243323232323243323221322121214444444444443333444444334444333344444444434333334443443343433332444444334444333344444433444433334433443333333322443344333333332244444444434333334343333343433232444444444343333343433333434332324443443343433332434333324343323244334433333233224332332232322221444444444433333344434433443333224444444433333333444344333332332244334433443333224433443344333322443344333322332244334433332233224444444443333333434333334332322244444444333333334343333332322222443344334332332243323322433232214433443333223322433233223221221144444343444433334444333344443333444343434343323244433332434332324444433344443333444433334444333344334332333332224433332233332222434343434343323243433232434332324343434343433232434332324343323243434332434332324343323243433232433243323232322143323221323221214443434344333332444333324433332244434343333232324443333233322221443343324433332244333322443333224433433233223221443333223322221143434343433232324343323243323221434343433232323243433232323221214332433243323221433232214332322143324332322132214332322132212110
private def ocode24 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,25,26,27,32,33,34,35,36,37,38,39,64,65,68,69,72,73,76,77,80,81,88,89,128,130,132,134,136,138,140,142,160,162,164,166,256,257,260,261,288,289,292,293,320,321,324,325,384,388,416,420,512,514,520,522,528,530,536,538,576,584,592,600,640,642,648,650,1024,1025,1040,1041,1056,1057,1088,1089,1104,1105,1280,1281,1312,1313,1344,1345,1536,1552,1600,1616,2048,2050,2064,2066,2080,2082,2176,2178,2208,2210,2304,2336,2432,2464,2560,2562,2576,2578,2688,2690,3072,3088,3104,3328,3360,3584,3600]
private def code25 : GraphCode := [3080,644,322,49,2824,712,3108,2338,1172,1074,833,209]
private def tcode25 := 0x4444444444444443444444444444444344444444444443434444444443434343444444444444443344444444444444334444444444443333444444444343333344444444444444434444444444444443444444444343434344444444434343434444444444444433444444444444443344444444333333334444444433333333444444444444444344444444444444434444444444444343444444444343434344444433444444334444443344444433444444334444333344444433434333324444443344444433444444334444443344444433433343324444443333333332444444334444443344444433444444334444443333333322444444333333332244444443444444434444443344444433444444434444434344444433433343324444443344444433444444334444443344444433444433334444443333333322444444334444443344444433444444334444443343334332444444334333433244444433444444334444443344444433444444333333332244444433333333224444444344444443444444334444443344444443444443434444443333333332444444334444443344444433444444334444443344443333444444333333332244444433444444334444443344444433444444334333433244444433333333224444443344444433444444334444443344444433333333224444443333333322444444444443444344444444444344434444444443434343444444444343434344444444444344334444444444434433444444444343333344444444434333334444444444434443444444444443444344444444434343434444444443434343444444444443443344444444443344334444444433333333444444443333333344444444434343434444444443434343444444444343434344444444434343434444433343434332444433334343333244443333434332324444333343433232444443334343433244443333333333324444433343334332444433333333323244444333434343324444333333333322444433333333322244443333333322224443444344434443443344334433443344434443434343434433443343324332444344334443443344334433443344334443443343433332443344333332332244434433444344334433443344334433443344334332433244334433433243324443443344434433443344334433443344334433333233224433443333223322434343434343434333333333333333324343434343434343333333333232323243434332434343323333332233333322434333324343323233333322323222214343433243434332333333223333332243334332433243323333332232223221434343324343433233333322333333223333332232323221333333222222221144444444444444434444444443434343444444444444434344444444434343434444443344444433444443334343433244443333444433334444333343433232444444444444444344444444434343434444444443434343444444444343434344444433444444334333433343334332333333333333333233333333323232324444444444444443444444444343434344444444444443434444444443434343444444334444443344443333434333324444333344443333444433334343323244444433444444333333333333333332433343334333433233333333323232324444443344444433333333223333332233333322333333223333332232322221444444434444444344444433433343324444444344444343444444334333433244444433444444334444433343334332444433334444333344443333333332224444443344444433443344334333433244334433433343324433443343324332444444334444443343334332433343323333332233333322333333223222322144444443444444434444333333333332444443434444434344443333333332324444443344444433444433333333332244443333444433334444333333332222444444334444443333333322333333224333433243334332333333223222322144444433444444333333332233333322333333223333332233333322222222114444444443434343444444444343434344444444434343434444444443434343444443334343433244444333434343324444333343433232444433334343323244444444434343434444444443434343444444444343434344444444434343434343433343434332433343334332433233333333323232323333333332323232444444444343434344444444434343434444444443434343444444444343434344444333434343324444333343433232444433334343323244443333434332324343433343434332333333333232323243334333433243323333333332323232434343324343433233333222323232213333322232323221333322223232212144434443434343434433443343324332444344434343434344334433433243324343433243434332433343324332433243433332434332323333332232323221444344334343433244334433433243324433443343324332443344334332433243434332434343324332433243324332333233223232322133223322322132214343434343434343333333333232323243434343434343433333333332323232434343324343433233333222323232214343323243433232333322223232212143434332434343323332332232323221433243324332433233223322322132214343433243434332323232213232322132323221323232212222221121212110
private def ocode25 : List Nat := [0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,32,33,34,35,36,37,48,49,50,51,52,53,64,65,66,67,72,74,80,81,82,83,128,129,132,133,136,140,144,145,148,149,192,193,200,208,209,256,257,258,259,264,266,288,289,290,291,320,321,322,323,328,330,512,513,516,517,520,524,576,577,584,640,641,644,645,648,652,704,705,712,768,769,776,832,833,840,1024,1026,1028,1032,1034,1036,1040,1042,1044,1056,1058,1060,1072,1074,1076,1152,1156,1160,1164,1168,1172,2048,2050,2052,2056,2058,2060,2080,2082,2084,2304,2306,2312,2314,2336,2338,2560,2564,2568,2572,2816,2824,3072,3074,3076,3080,3082,3084,3104,3106,3108]
private def code26 : GraphCode := [3080,772,194,49,2696,1352,2596,1300,2210,1106,673,337]
private def tcode26 := 0x4444444444444444444444444444444444444444444444444444444443434333444444444444444444444444444444444444444444443333444444444343333344444444444444444444444444443333444444444444444444444444434333334444443344444333444444334444333344444433444433334444443343433332444444444444444444444444444444444444444444334433444444444333433344444444444444444444444444444444444444443333333344444444333333334444443344444433444444334444333344444433443344334444443333333322444444334444433344444433444433334444443333333322444444333333332244444444444444444444444444334433444444444444444444444444433343334444443344444433444444334433443344444433444433334444443333333322444444444444444444444444333333334444444444444444444444443333333344444433444443334444443333333322444444334444333344444433333333224444443344434433444444334433443344444433443344334444443343334332444444334443443344444433443344334444443333333322444444333333332244444433444344334444443333333322444444334433443344444433333333224444443343434332444444333333332244444433333333224444443333333322444444444444444444444444444444444444444443434343444444444343433344444444444444444444444444444444444444444343333344444444434333334444434344444343444433334444333344444343434343434444333343433232444443334444433344443333444433334444333343433232444433334343323244444444444444444444444444444444444444444333433344444444433343334444444444444444444444444444444444444444333333334444444433333333444443334444433344443333444433334444433343334332444433333333322244444333444443334444333344443333444433333333322244443333333322224443444344434443443344334433443344434443434343434433443343324332444344334443443344334433443344334443443343433332443344333332332243434343434343433333333333333332434343434343434333333333323232324343433243434332333333223333332243433332434332323333332232322221444344334443443344334433443344334433443343324332443344334332433244434433444344334433443344334433443344333332332244334433332233224343433243434332333333223333332243334332433243323333332232223221434343324343433233333322333333223333332232323221333333222222221144444444444444444444444443434343444444444444444444444444434343334444434344444343444443434343434344443333444433334444333343433232444444444444444444444444434333334444444444444444444444444343333344444333444443334444333343433232444433334444333344443333434332324443444344434443444344434343434344334433443344334433443343324332434343434343434343434343434343433333333333333332333333333232323244434433444344334443443343433332443344334433443344334433333233224343433243434332434333324343323233333322333333223333332232322221444444444444444444444444433343334444444444444444444444444333433344444333444443334444433343334332444433334444333344443333333332224444444444444444444444443333333344444444444444444444444433333333444443334444433344443333333332224444333344443333444433333333222244434433444344334433443343324332443344334433443344334433433243324343433243434332433343324332433233333322333333223333332232223221444344334443443344334433333233224433443344334433443344333322332243434332434343323333332232323221333333223333332233333322222222114444444343434343444444434343434344444443434343434444443343434332444443434343434344444343434343434444333343433232444433334343323244444343434343434444333343433232444443434343434344443333434332324444433343434332444433334343323244443333434332324444333343433232444344434343434344434443434343434433443343324332443344334332433243434343434343434343434343434343333333333232323233333333323232324343433243434332434333324343323243334332433243323333332232323221434343324343433243433232434332323333322232323221333322223232212144434443434343434433443343324332444344434343434344334433433243324343433243434332433343324332433243433332434332323333332232323221434343434343434333333333323232324343434343434343333333333232323243434332434343323333322232323221434332324343323233332222323221214443443343434332443344334332433244334433433243324433443343324332434343324343433243324332433243323332332232323221332233223221322143434332434343323332332232323221433243324332433233223322322132214343433243434332323232213232322132323221323232212222221121212110
private def ocode26 : List Nat := [0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,32,33,34,35,36,37,48,49,50,51,52,53,64,65,66,67,72,74,80,81,82,83,128,129,130,131,136,138,160,161,162,163,192,193,194,195,200,202,256,257,260,261,264,268,272,273,276,277,320,321,328,336,337,512,513,516,517,520,524,544,545,548,549,640,641,648,672,673,768,769,772,773,776,780,1024,1026,1028,1032,1034,1036,1040,1042,1044,1088,1090,1096,1098,1104,1106,1280,1284,1288,1292,1296,1300,1344,1352,1360,2048,2050,2052,2056,2058,2060,2080,2082,2084,2176,2178,2184,2186,2208,2210,2560,2564,2568,2572,2592,2596,2688,2696,2720,3072,3074,3076,3080,3082,3084]
private def code27 : GraphCode := [3104,784,2568,1284,162,81,928,3152,2122,1094,649,389]
private def tcode27 := 0x4444444444444444444444444444444444444444444444444443444344434443444444444444444444444444444444444444444444444343434343434343434344444444444444444444444444444433444444444444444444334433443344334444444444444443444444444444443344444444444443433333333333333332444444444444444444444444443344334444444444444444444344434433443344444444443344334444444444334433444444444333333343434343433233324444444444444444444444444433443344444444444444444433443344334433444444444433443344444444443344334444444433333333333333333322332244444444444444444444443344444433444444444444444444434433444344334444443344444433444444334444443344444333444433334343433243433332444444444444444444444433444444334444444444444444443344334433443344444433444444334444443344444433444433334444333333333322333333224444444444444444443344334433443344444444444444444433443344334433443344334433443344334433443344334333433343333333433243324332332244444444444444444433443344334433444444444444444444334433443344334433443344334433443344334433443333333333333333333322332233223322444444444444444444444444444444444444444443434343444344434343434344444444444444444444444444444444444444444343434343434343434343434444444443434343444444444333333344444444434343434433443343323332444444444343434344444444333333334444444443434343333333333232323244444444444333334444444444333333444444444343333344434443433233324444444444333333444444444433333344444444433333334343434343323232444444444343333344444444433333334444444443433333443344334332332244444444333333334444444433333333444444443333333333333333322222224444444444443333444444334444333344444444434333334443443343433332444444334444333344444433444433334343433343433232434343324343323244444444434333334433443343333322444444444343333344334433433233224443443343433332443344333333332243433333434332323332332232322221444444444443333344334433443333224444444443433333443344334332332244334433443333224433443344333322433343334332322243324332433232214444444443433333443344334332332244444444434333334433443343323322443344333332332244334433332233223333333332322222332233223221221144444444444444444444444444444444444443434444434344434343444343434444444444444444444444444444444444444343444443434343434343434343444443434444434344444333444433334444434344444343443343324433333244444343444443434444333344443333444443434444434333333232333332324444444444443333444444444433333344444343444433334443434344333332444444444433333344444444443333334343434343333232434343434332323244444343444433334433433344333322444443434444333344334332443333224443434344333332443333334433332243434343333332323332323233222221444444434444333344444433444433334444434344443333444343324443333244444433444433334444443344443333444443334444333343434332434332324444434344443333444443334444333344444343444433334433433244333322444433334444333344443333444433334444333344443333333332223333222244444443444433334433443344333322444443434444333344334332443333224433443344333322443344334433332243334332433332224332433243323221444443434444333344334332443333224444434344443333443343324433332244333332443333224433332244333322333332323333222233223221332222114444444444444444444444444444444443434343434343434343434343434343444444444444444444444444444444444343434343434343434343434343434343434343434343434333433343333333434343434343434343324332433232324343434343434343333333333333333343434343434343433232323232323232444444444443333344444444443333334343434343433232434343434332323244444444443333334444444444333333434343434332323243434343433232324343434343433232433343334332322243434343434332324332433243323221434343433332323233333333332222224343434332323232323232323221212144444443444433334444443344443333434343434343323243434332434332324444443344443333444444334444333343434332434332324343433243433232434343434343323243334332433332224343434343433232433243324332322143433332434332323333332233332222434332324343323232323221323221214443444344433332443344334433332243434343434332324332433243323221443344334433332244334433443333224332433243323221433243324332322143434343434332324332433243323221434343434343323243324332433232213332333233322221332233223322221132323232323221213221322132212110
private def ocode27 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,34,36,38,40,42,64,65,66,67,68,69,70,71,72,73,74,75,80,81,84,85,88,89,128,129,130,131,132,133,134,135,136,137,138,139,160,162,164,166,168,170,256,257,260,261,272,273,276,277,288,292,384,385,388,389,416,420,512,513,520,521,528,529,536,537,544,552,640,641,648,649,672,680,768,769,784,785,800,896,897,928,1024,1026,1028,1030,1040,1044,1056,1058,1060,1062,1088,1090,1092,1094,1104,1108,1280,1284,1296,1300,1312,1316,2048,2050,2056,2058,2064,2072,2080,2082,2088,2090,2112,2114,2120,2122,2128,2136,2560,2568,2576,2584,2592,2600,3072,3074,3088,3104,3106,3136,3138,3152]
private def code28 : GraphCode := [3200,2336,1552,832,2244,706,1080,305,1162,2092,325,531]
private def tcode28 := 0x4444444444444443444444444444444344444444444444434444444444444443444444444444444344444444444444334444444444434443444444444433443344444444444444434444444444444343444444434444444344444343444443434444444444444443444444444444333344434443444344434333333333333332444444444444443344444444444444334444444444444433444444444444443344444444443344334444444444334433444444444433443344444444443344334444444444334433444444444333433344334433443344334333433343334332444444444433443344444444333333334433443344334433433333333322332244444444444443434444444444443333444444444444333344444444444433334444444444444343444444444444333344444444333333334444444433333333444444444444434344444444444433334444443344443333444433334444333344444444444443434444444444443333443344333333333243333333333322224444444444443333444444444444333344444444444433334444444444443333444444443333333344444444333333334444444433333333444444443333333344444444433333334444444443333333443344334333332243333333433332224444444433333333444444443333333344334433332233224333333332222222444444434444444344444443444444434444444344444443444444434444444344444343444443434444333344443333444443434343434344443333333333324444434344444343444443434444434344444343444443434444434344444343444443434444434344443333444433334343434343434343433332323333323244444443444444334444443344444433444444334444443344444433444444334444434343334332444433333333332244444333433343324444333333333322444443434333433244444333433343324333433243334332433343324333433244444343433343324444333333333222433343324332433243333222322232214444434344444343444433334444333344444333444433334444333344443333444443434444434344443333444433334444433333333232444433333333222244444343444443434444333344443333444443334444333344443333444433334444434344444343444433334444333343334332333332324333322233332222444443434444333344443333444433334444433344443333444433334444333344444343333332324444333333332222444443333333322244443333333322224444434343333232444433334333322243334332433332224333322243333222444443433333323244443333333322224333433232223221433332223222211144444444444344434443444344434443444344434443444344434443444344434444444444434443444344334443443344434443444344434433443344334433444444444443444343434343434343434443444344434443434343434343434344444444444344434343333343433332444344434443444343323332333233324444444444334433444344334433443344334433443344334433443344334433444444444433443344434433443344334433443344334433443344334433443344444444443344334343433343324332443344334433443343324332433243324444444444334433434333333332332244334433443344334332332233223322444444444443434344434433444333324443443344433332444344334443333244444444434343434443443343433332443344333332333244334433333233224444444443434343434333334343323244434433434333324343333243433232444444444343434343433333434332324433443333323332433233223232222144444444443333334443443344333322443344334433332244334433443333224444444433333333444344333332332244334433332233224433443333223322444444444333333343433333433232224433443343323322433233224332322144444444333333334343333332322222443344333322332243323322322122114443444344434443444344434443444344434443444344434443444344434443444343434343434344433332434333324443434343434343443333323332333243434343434343434343434343434343434343434343434343434343434343434343434343434343434332324343323243434343434343434332323232323232444344434433443344434433443344334433443344334433443344334433443344434343433243324443333233323322443343324332433244333322332233224343434343324332434343324332433243324332433243324332433243324332434343434332433243433232323232214332433243324332433232213221322144434343444343434443333244433332444343324443333244433332444333324443434343434343444333324343323244334332333232324433332233322221434343434343434343433232434332324343433243433232434332324343323243434343434343434343323243433232433243323232323243323221323221214443434344333332444333324433332244334332443333224433332244333322444343433332323244433332333222214433433233223221443333223322221143434343433232324343323243323221433243324332322143323221433232214343434332323232434332323232212143324332322132214332322132212110
private def ocode28 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,25,26,27,32,33,36,37,40,41,44,45,48,49,56,57,64,65,66,67,68,69,70,71,128,130,132,134,136,138,140,142,192,194,196,198,256,257,260,261,272,273,288,289,292,293,304,305,320,321,324,325,512,513,514,515,528,529,530,531,576,577,578,579,640,642,704,706,768,769,784,785,832,833,1024,1026,1032,1034,1040,1042,1048,1050,1056,1064,1072,1080,1152,1154,1160,1162,1536,1538,1552,1554,1664,1666,2048,2052,2056,2060,2080,2084,2088,2092,2112,2116,2176,2180,2184,2188,2240,2244,2304,2308,2336,2340,2368,2372,3072,3080,3104,3112,3200,3208]
private def code29 : GraphCode := [3328,2688,1064,580,1632,2324,2200,1346,673,282,149,99]
private def tcode29 := 0x4444444444444444444444444444444444444444444444334444444444444433444444444444434344444444444443434444444444443333444444444444333344444444444444444444444444444444444444444444443344444444444344334444444444443333444444443333333344444444444433334444444433333333444444444444444444444444444444444444444444443333444433334444333344444444444443434444444344444343444444444444333344443333444433334444444444444444444444444444444443434333434333334343333343433333443344334333333344334433333333334333433343333333333333333333333344444444444444334444444444334433444444444444443344444444443344334444444444443333444444443333333344444444444433334444444433333333444444444444443344444444443344334444444444444433444444444433443344444444444433334444444433333333444444444444333344444444333333334444444444444433444344434433443344444444444433334333333343333322444444444444333344434443333333324444444444443333333333333333222244334433443344334433443344334433433343334333332243333333433233224433443343333322443344333322332243334333433332223333333332222222444444444444434344444343444443434444444444443333444433334444333344444444444443434444434344444343444444444444333344443333444433334444444444444343444343434443434344444444444433334443333344433332444444444444333343334333333332324444444444443333333333333333222244444444444443434444434344444343444444444444333344443333444433334444444444444343444443434444434344444444444433334444333344443333434343434343434343434343434343434343433343433232434332324343323243334333433332324333433233333232433343334333322233333222333322224444444444444333444343434433433244444444444433334433333344333322444444444444333343434343333332324444444444443333333333333333222244444444444443334433433344334332444444444444333344333333443333224444444444443333433343333333322244444444444433333333333333332222444444444444433343434343433343324444444444443333433333334333322244444444444433334343434333333232444444444444333333333333333322224333433343334332433243324332433243334333433332224332322243323221433343334333322243324332322232214333433343333222322232223222211144444444444444444444444444444444444344434443443344434433444344334443444344434343444344434343434344434443444333324443443343433332444444444444444444444444444444444443443344434433444344334443443344334433443333334433443333333333443344334433332244334433333233224444444444444444444444444444444443434343434333334343333343433333444344434343434344434443434343434343434343433232434333324343323244444444444444444444444444444444434343334343333343433333434333334433443343333333443344333333333343324332433232223332332232322222444344434443443344434443443344334443444344434433443344334433443344434443444333324443444333323332444344434443333244334433333233224433443344334433443344334433443344334433443344334433443344334433443344334433332244334433332233224433443344333322443344333322332244434443444344334443444344334433434343434343333243323332433233224443444343433332444344433332333243434343434332323332333232322221443344334433443344334433443344334332433243323322433233224332332244334433433233224433443333223322433243324332322133223322322122114443444344434343444343434443434344434443444333324443333244433332444344434443434343434343434343434443444344433332434333324343323244434443444343434443434344434343444344334443333244433332444333324433443344333332433243323332323244334433443333223332332233322221434343434343434343434343434343434343434343433232434332324343323243434343434343434343434343434343434343434343323243433232434332324343434343434343434343434343434343434332434332324343323243433232433243324332323243324332323232324332433243323221323232213232212144434443444343324443434344334332444344434443333244333332443333224443444344433332434343433332323244434443444333323332333233322221443344334433433244334332443343324433443344333322443333224433332244334433443333224332433233223221443344334433332233223322332222114343434343434332434343434332433243434343434332324332323243323221434343434343323243434343323232324343434343433232323232323232212143324332433243324332433243324332433243324332322143323221433232214332433243323221433243323221322143324332433232213221322132212110
private def ocode29 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,19,20,21,22,23,24,25,26,27,32,33,34,35,40,41,42,43,64,65,66,67,68,69,70,71,96,97,98,99,128,129,132,133,136,137,144,145,148,149,152,153,160,161,168,169,256,258,260,262,264,266,272,274,276,278,280,282,320,322,324,326,512,513,516,517,544,545,576,577,580,581,608,609,640,641,644,645,672,673,1024,1026,1032,1034,1056,1058,1064,1066,1088,1090,1120,1122,1280,1282,1288,1290,1344,1346,1536,1568,1600,1632,2048,2052,2056,2064,2068,2072,2176,2180,2184,2192,2196,2200,2304,2308,2312,2320,2324,2328,2560,2564,2688,2692,3072,3080,3328,3336,3584]
private def code30 : GraphCode := [3584,448,3360,2704,1352,708,2098,1066,534,297,149,77]
private def tcode30 := 0x4444444444444444444444444444444444444444444444444444444444444443444444444444444444444444444444444444444444444444443344334433443344444444444444444444444444444444444444444433443344444444443344334444444444444444444444444444444444334433443344334433443344334433444444444444444444444433444444334444444444444444444444334444443344444444444444444433443344334433444444444444444444334433443344334443443344334433444344334433443344434433443344334443443344334433443344334433443344334433443344334433443344334433443344334433443344444444444444444444444444444444444444444343434344444444434343434444444444444444444444444444444443433333434333334333333333333333444444444444444444444444444444444444444443333333444444443333333344444444444444444444444444444444433333334333333343333333333333334443443344434433444344334443443343433333434333334343333343433332444344334443443344334433443344334343333343433333433233223332332244434433443344334443443344334433434333334332332243433333333233224433443344334433443344334433443343323322433233224332332233223322444444444444444444444343444443434444444444444444444443434444434344444444444444444343434333333333444444444444444443333333333333334443444344334433434343433333333344434443443344334343434333333332444344434433443343434343333333334433443344334433433233323322332244444444444444444444433344443333444444444444444444443333444433334444444444444444433343333333333344444444444444444333333333333333444344334433443343434332333333224443443344334433434333323333332244334433443344334332433233223322443344334433443343323322332233224443444344434443434343434343434343434343434343434343434343434343444344434443443343434343333333334343333343433333433333333333333344434443443344334343434333333333434343434332333243434343323232324443444344334433434343433333333343323332433233224332323232222222444344334443443343434332434333324343333343433333434332324343323244434433444344334332433233323322434333334343333343323222323222224443443344334433434343323332332243433332433233224343323232322221443344334433443343324332332233224332332243323322433232213221221144444444444443434444444444444343444444444444434344444444444443434444444444444333444444443333333344443333444433334333333333333332444444444433433344444444333333334444444444333333444444443333333344444444443343334444444433333333443333334433332243333333332233224444443344444333444444334444333344443333444433334444333344443333444444334444433344334433333333224444333344443333433333223333332244434433443343334443443333333333444333334433333343433333333333334433443344334332443344333322332244333322443333224332332233223322444444444343434344444444434343434444444443434343444444444343434344444444434343334444444433333333434333334343323243333333323232324444444443334333444444443333333344444444433333334444444433333333444444444333433344444444333333334333333343323222433333333222222244434433434343324443443343433332434333334343323243433333434332324443443343434332443344333332332243433332434332324332332232322221444344334332433244434433333233224343333343323222434333333232222244334433433243324433443333223322433233224332322143323322322122114444434344444343444443434444434344444343444443434444434344444343444443434444433343434343333332324444333344443333433332323333323244434343443343324343434333333232444343434433333243434343333332324443434344334332434343433332323244333332443333224332323233222221444443334444433344444333444433334444333344443333444433334444333344444333444443334333433233333222444433334444333343333222333322224443433244334332434343323333322244433332443333224343323233332222443343324433433243324332332232214433332244333322433232213322221143434343434343434343434343434343434343434343434343434343434343434343434343434332434343433232323243433232434332324332323232323232434343434332433243434343323232324343434343323232434343433232323243434343433243324343434332323232433232324332322143323232322121214343433243434332434343324343323243433232434332324343323243433232434343324343433243324332323232214343323243433232433232213232212143434332433243324343433232323221434332324332322143433232323221214332433243324332433243323221322143323221433232214332322132212110
private def ocode30 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,40,41,42,43,48,49,50,51,64,65,68,69,72,73,76,77,128,129,132,133,144,145,148,149,192,193,196,197,256,257,264,265,288,289,296,297,320,321,328,329,384,385,448,449,512,514,516,518,528,530,532,534,576,580,640,644,656,660,704,708,1024,1026,1032,1034,1056,1058,1064,1066,1088,1096,1280,1288,1312,1320,1344,1352,1536,1538,1600,2048,2050,2064,2066,2080,2082,2096,2098,2176,2192,2304,2336,2432,2560,2562,2576,2578,2688,2704,3072,3074,3104,3106,3328,3360,3584,3586]
private def code31 : GraphCode := [3840,3264,2720,1680,2376,1348,562,270,177,77,43,23]
private def tcode31 := 0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444443443344334433434343333333333343433333433333334343333333333333443344334433443343334333333333334333333343333333433333333333333344444444444444444444444444444444444444444444444444444444444444444443434343434343443343333333333344333333433333334433333333333333444444444444444444444444444444444444444444444444444444444444444444334333433343334433433333333333443333334333333344333333333333334444444444444444444444444444444444444444444444444444444444444444434343434343434343334333333333334333333343333333433333333333333343434333433343334343433333333333434333334333333343433333333333334333433343334332433343333222322243333222433332224332322232222222444444444444444444444444444444444444444443333333444444443333333344444444444444444444444444444444443333334333333344333333333333334444444444334433444444443333333344444444433333334444444433333333443344334433443344334333333333334433333343333333443333333333333344444444444444444444444444444444434333334333333343433333333333334444444444444444444444444444444443333333433333334333333333333333444344334433443343434333333333334343333343323322434333333232222244334433443344334333433333333333433233224332332243323222322222224444444443434343444444443333333344444444433333334444444433333333444343434343434344334333333333334433333343323232443333333322222244444444433343334444444433333333444444444333333344444444333333334433433343324332443343333322322244333333433232224433333333222222434343434343434343434333333333334343333343333333434333333333333343434343434343434333433333333333433232324332323243323222322222224343433343324332434343333232322243433333433232224343333332322222433343334332433243334333322232224332322243323221433232223221211144444444444444444444433344443333444444444444444444443333444433334444444444444444443343333333333344444444444444444433333333333333444444334444443344444333444433334444333344443333444433334444333344334433443344334433433333333333443333334333333344333333333333334444444444444444434343333333333344444444444444444343333333333333444444444444444443334333333333334444444444444444433333333333333344434433443344334343433233333322434333334333333343433232333322224433443344334433433243323322332243333333433333334332322232222222444443434444434344444333444433334444333344443333444433334444333344434343434343434433433233333232443333334333333344333322333322224444433344444333444443334444333344443333444433334444333344443333443343324333433244334332333332224433332243333222443333223333222243434343434343434343433333333333434333334333333343433333333333334343434343434343433243323232323243333333433333334332322232222222434343324333433243434332333332224343323243333222434332323333222243334332433343324332433232223221433332224333322243323221322221114444444444444444444443333333333344443333433333334444333333333332444444444444444444334333333333334433333343333333443333223322332244444433443344334444433333333322444433334333332244443333333333224433443344334433443343323322332244333322433233224433332233223322444444444444444443434333333333334343333343333333434332323232323244444444444444444333433333333333433333334333333343323222322222224443443344334433434343323332332243433332433233224343323232322221443344334433443343324332332233224332332243323322433232213221221144444343434343434444433333333232444433334333323244443333333332324443434343434343443343323332323244333332433232324433332233222221444443334333433244444333333332224444333343333222444433333333222244334332433243324433433233223221443333224332322144333322332222114343434343434343434343323232323243433232433232324343323232323232434343434343434343324332323232324332323243323232433232213221212143434332433243324343433232323221434332324332322143433232323221214332433243324332433243323221322143323221433232214332322132212110
private def ocode31 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,40,41,42,43,48,49,50,51,64,65,68,69,72,73,76,77,128,129,144,145,160,161,176,177,192,193,256,258,260,262,264,266,268,270,320,324,328,332,512,514,528,530,544,546,560,562,640,656,672,688,768,770,1024,1028,1040,1044,1088,1092,1152,1168,1216,1280,1284,1344,1348,1536,1552,1664,1680,1792,2048,2056,2080,2088,2112,2120,2176,2208,2240,2304,2312,2368,2376,2560,2592,2688,2720,2816,3072,3136,3200,3264,3328,3392,3584,3712,3840]
private def code32 : GraphCode := [3840,3712,2400,3152,808,1172,652,354,149,83,43,15]
private def tcode32 := 0x4444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444433343334333433344444444444444444333333333333333433343334333333343334333333333334333333343333333433333333333333344444444444444444444444444444444444444444444444444444444444444444444444444444444444344333333333344444444444444444343333333333333444444444444444444444444444444444444444444444444444444444444444444334433433333334433443333333333433333334333333343333333333333334444444444444444434343334333433344444444444444444343333333333333444444444444444443434333333333334444444444444444434333333333333344444444444444444333433343334333444444444444444443333333333333334333433343333333433243323222322243333333433333334332322232222222444444444444444444444444444444444444433343434333444433333333333344444444444444444444444444444444444433334343333344443333333333334444444444444444444444444444444443334333433343334333333333333333444444444444444444444444444444444333333343333333433333333333333344444333434343334444433343334333444443334343433344443333333333334444433343433333444443333333333344443333434333334444333333333333433343334333433343334333433343334333433343334333433332223222322243334333433333334333433333333333433332224332322243333222322222224444444444444444444444444444444443434333434343334343333333333333444344334343333344434433333333334343333343433333434333323232222244444444444444444444444444444444433343334333433343333333333333334433443343333333443344333333333343323322433232224332332232222222434343334343433343434333433343334343433343434333434332323232322243434333434333334343433232323222434333334343333343433232323222224333433343334333433343334333433343334333433343334332322232223222433243324332322243324332322232224332322243323222433232213221211144444444444444334444444444444433444443334444433344443333444433334444444444443333444444444444333344443333444433334444333344443333444444444433443344444444443344334333433343334333433333333333333344444444433333334444444433333333433333334333333343333333333333334444433344444333444443334444433344444333444443334444333344443333444443334444333344444333444433334444333344443333444433334444333343334333433343334333433343334332433343334333433343333222333332224333433343333222433343333333322243333222433332224333322233332222444444334444443344434433443344334444433344444333434333333333333344444433444433334443443333333322444433334444333343433332333322224433443344334433443344334433443343334333433343334333333333333333443344334333332244334433332233224333332243333222433233223222222244444333444443334343433243334332444443334444433343433232333332224444433344443333434343323333322244443333444433334343323233332222433343334333433343324332433243324333433343334333433232223222322243334332433332224332433232223221433332224333322243323221322221114444444444434433444444444433443344444333434343324444333333333322444444444343333344444444333333334444333343433232444433333333222244444444443344334444444444334433433343334332433243333333332233224444444443333333444444443333333343333333433232224333333332222222444443334343433244444333433343324444433343434332444433333333322244444333434332324444433333333222444433334343323244443333333322224333433343324332433343334332433243334332433243324333322232223221433343334332322243334333322232224333322243323221433332223222211144434433444344334443443344334433434343324343433243433332333233224443443343433332444344333332332243433332434332324343333232322221443344334433443344334433443344334332433243324332433233223322332244334433433233224433443333223322433233224332322143323322322122114343433243434332434343324332433243434332434343324343323232323221434343324343323243434332323232214343323243433232434332323232212143324332433243324332433243324332433243324332433243323221322132214332433243323221433243323221322143323221433232214332322132212110
private def ocode32 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,40,41,42,43,64,65,66,67,80,81,82,83,96,97,98,99,128,129,132,133,136,137,140,141,144,145,148,149,256,258,264,266,288,290,296,298,320,322,352,354,512,516,520,524,544,552,640,644,648,652,768,776,800,808,1024,1028,1040,1044,1088,1104,1152,1156,1168,1172,1280,1344,1536,1540,1664,1668,1792,2048,2064,2080,2112,2128,2144,2176,2192,2304,2336,2368,2400,2560,2592,2688,2816,2848,3072,3088,3136,3152,3200,3216,3328,3392,3584,3712,3840]
private def code33 : GraphCode := [7680,6416,2696,5188,1570,4304,2344,1316,706,277,153,71,43]
private def tcode33 := 0x44444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444433344444333444444444444444444444333444443334444444444444444443343334433333344444444444444444333433333333333444443334444333344444333444433334444333344443333444433334444333344334333443333334433433344333333333333333333333333333333333333334444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444443433333444444444444444443333333433333334444444444444444444444444343333344444444444444443333333333333333444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444443333444444444333333344443333444433334333333343333333444444444333333344444444433333333333333333333333333333333333333344444444444444444444444443434333444444444444444443334333433343334444444444444444444444444343333344444444444444444333433333333333444444444444444444444444434333334444444444444444433333334333333344444444444444444444444443433333444444444444444433333333333333334444444444444444433343334333433344444444444444444333433343334333444444444444444443334333433333334444444444444444433343333333333344444333444433334333433343333222444433334444333343333222433332224333433343333333433343334332322233333333333333333222322232222222444444444444444444444444444444444444444444444444444444444444444444444443444444334444444344444433444444434444333344444433444433334444444444444444444444444444444444444444444444444444444444444444444444434444443344444443444444334444434344443333444433334444333344444444444444444444444444444444444444444444444444444444444444444443444344334433443344334433443344434443333333334433443333333333444444444444444444444444444444444444444444444444444444444444444444334433443344334433443344334433333333333333333333333333333333334444444444444444444443434444433344444444444444444444433344444333444443434444333344444343444433334444434344443333444443334444333344444343444433334444434344443333444443434444333344443333444433334444434344443333444443434444333344444343444433334444333344443333444444444444444444444333444443334444444444444444444443334444433344434343443333334433433244333322434343433333333343334332333332224444433344443333444443334444333344443333444433334444333344443333443343324433332244334332443333223333323233332222333332223333222244444444444444444444444444444444444444444444444444444444444444444444444344443333444344434343333344444443444433334433443333333333444444434444333344434443434333334444434344443333433333334333333344444443444433334443444343433332444443434444333333333332333322224444444444444444444444444444444444444444444444444444444444444444444344434333333344334433433333334443444333333333443344333333333344444433444433334433443343333333444433334444333343333333433333334433443343333322443344334332332233333332333322223322332232222222444444444444444443434343434343334444444444444444433343334333433344444343444433334343434343433232444443434444333343334332333332224444434344443333434343434343323244444343444433334333323243333222444443434444333343434343434332324444434344443333333332323333222244444444444444444333433343334333444444444444444443334333433343334343434343333333433243324332322243434343333333334332433232223222444443334444333343334332433332224444333344443333433332224333322243334332433332224332433243323221333332323333222232223221322221114444444444444444444444444444444444444444444344434444444444334433444444444444444444444444444444444444444443433333444444443333333344444444444444444444444444444444444444444443443344334433443344334444444444444444444444444444444444444444434333333333333333333333444444444444444444444444444444444444444444434443444444444433443344444444444444444444444444444444444444443333333344444444333333334444444444444444444444444444444444434433444344334433443344334433444444444444444444444444444444443333333333333333333333333333333344444444444444444444444444444444444444444443434344334333443343334444444444444444444444444444444444444444434333334333433333333333444444444444444444444444444444444444444444433333443333334433333344444444444444444444444444444444444444444343333333333333333333334444444444434343443343334433433344444444444343434433433344334332444444444433333344334333443333334444444433333333433343333322322244434333444333334433433344333333444333334443333244333322443333224433433344333333443343334433333333333333333222223322322233222222444444444443444344444444444344334444444444434443444444444433443344444444434333334444444443433333444444444343333344444444333333334444444443433333444444444343333344444444434333334333333343323322444444444343333344444444434333334444444443433333333333333232222244444444444344434444444444334433444444444443444344444444443344334444444443333333444444444333333344444444333333334444444433333333444444444343333344444444433333334343333343433332433333334332332244444444433333334444444443333333333333333232222233333333322222224444444443434343444444444343433344444444434343434333433343324332444444444343333344444444434333334444444443433333433343333232322244444444434333334444444443433333444444444343333343333333433232224444444443433333444444444343333344444444434333333333333332322222444444444343434343334333433243324444444443434343433343334332433244444444433333334333433343323222444444443333333343334333322232224343433343433232433343334332322243433333434332324332322243323221433343334332322243334333433232223333333332322222322232223221211144444443444444434444444344444433444344434443444344334433443344334444444344444433444444434444443344434443434333324433443333333322444444434444443344444443444444334443444344434433443344334433443344444443444444334444444344444433434343434343333233333332333333224443444344434443443344334433443344434443444344434433443344334433444344434433443344334433443344334443444333323332443344333322332244434433444344334433443344334433444344334443443344334433443344334433443344334433443344334433443333323332333233223322332233223322444443434444434344444343444443334443434344434343443343324433433244444343444433334444434344443333434343434343323243334332333332224444434344443333444443434444333344434343444333324433333244333322444443434444333344444343444433334343434343433232333332323333222244434343444343434433433244334332444343434443434344334332443343324443434344333332443343324433332243434343333232324332433233223221444343324443333244334332443333224443333244433332443333224433332244334332443333224433433244333322333232323332222133223221332222114443444344434443444344434443443344434443444344434433443344334433444344434343333244434443434333324443444343433332443344333332332244434443434333324443444343433332434343434343333243323332433233224443444343433332444344434343333243434343434332323332333232322221444344434443444344334433443344334443444344434443443344334433443344434443433233324433443343323322444344433332333244334433332233224443443343433332443344334332332243433332434333324332332243323322443344334332332244334433433233223332333232322221332233223221221143434343434343434343434343434332434343434343434343324332433243324343434343433232434343434343323243434343434332324332433232323221434343434343323243434343434332324343434343433232433232324332322143434343434332324343434343433232434343434343323232323232323221214343434343434343433243324332433243434343434343434332433243324332434343434332323243324332433232214343434332323232433243323221322143434332434332324332433243323221434332324343323243323221433232214332433243323221433243324332322132323232323221213221322132212110
private def ocode33 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,32,33,34,35,36,37,38,39,40,41,42,43,64,65,66,67,68,69,70,71,80,81,84,85,128,129,130,131,136,137,138,139,144,145,152,153,192,193,194,195,208,209,256,257,260,261,264,265,272,273,276,277,280,281,288,289,292,293,296,297,512,514,520,522,544,546,552,554,576,578,640,642,648,650,704,706,1024,1026,1028,1030,1056,1058,1060,1062,1088,1090,1092,1094,1280,1284,1312,1316,1536,1538,1568,1570,1600,1602,2048,2056,2064,2072,2080,2088,2176,2184,2192,2200,2304,2312,2320,2328,2336,2344,2560,2568,2592,2600,2688,2696,3072,3104,3328,3360,3584,3616,4096,4100,4112,4116,4160,4164,4176,4180,4224,4240,4288,4304,4352,4356,4368,4372,4608,4672,4736,4800,5120,5124,5184,5188,5376,5380,5632,5696,6144,6160,6272,6288,6400,6416,6656,6784,7168,7424,7680]
private def c1_0 : List GraphCode := [code0]
private def c2_0 : List GraphCode := [code0]
private def c2_1 : List GraphCode := [code1]
private def c2_2 : List GraphCode := [code2]
private def c3_3 : List GraphCode := [code3,code4]
private def c3_4 : List GraphCode := [code5,code6,code7]
private def c3_5 : List GraphCode := [code8]
private def c4_7 : List GraphCode := [code16,code11,code10,code14,code15,code12,code17,code13,code9]
private def c4_8 : List GraphCode := [code19,code20,code18]
private def c4_9 : List GraphCode := []
private def c5_12 : List GraphCode := [code30,code31,code32,code24,code28,code23,code29,code27,code26,code25,code21,code22]
private def c5_13 : List GraphCode := [code33]
private def c5_14 : List GraphCode := []
private def c6_18 : List GraphCode := []
private def entc2_1_code0 : List Entry := [([],0,[0])]
private def entc2_2_code0 : List Entry := [([0],0,[0,1])]
private def entc3_3_code2 : List Entry := [([],0,[2,0,1])]
private def entc3_3_code1 : List Entry := [([0],0,[0,1,2]),([1],1,[0,2,1])]
private def entc3_3_code0 : List Entry := [([0,0],1,[0,1,2])]
private def entc3_4_code2 : List Entry := [([0],0,[0,2,3,1]),([1],1,[1,3,2,0]),([2],1,[0,3,2,1])]
private def entc3_4_code1 : List Entry := [([0,1],1,[0,1,3,2]),([1,1],2,[0,3,1,2])]
private def entc3_5_code2 : List Entry := [([1,2],0,[0,3,4,2,1])]
private def entc4_7_code8 : List Entry := [([0],8,[5,6,0,1,2,3,4]),([1],2,[6,3,4,1,2,5,0]),([2],2,[6,2,4,0,3,5,1]),([3],1,[6,4,2,3,0,1,5]),([4],2,[6,1,3,0,4,5,2]),([5],1,[6,3,1,4,0,2,5]),([8],2,[6,0,2,1,4,5,3]),([10],1,[6,2,0,4,1,3,5]),([16],2,[6,0,1,2,3,5,4]),([20],1,[6,1,0,3,2,4,5]),([24],1,[6,0,1,2,3,4,5])]
private def entc4_7_code5 : List Entry := [([1,8],8,[1,2,0,5,6,4,3]),([1,10],2,[2,3,6,4,0,1,5]),([1,12],2,[1,3,6,4,0,2,5]),([2,4],8,[0,3,1,5,6,4,2]),([2,5],2,[3,2,6,4,1,0,5]),([2,12],2,[0,2,6,4,1,3,5]),([3,4],2,[3,1,6,5,2,0,4]),([3,5],1,[3,6,1,2,5,4,0]),([3,8],2,[2,0,6,5,3,1,4]),([3,10],1,[2,6,0,3,5,4,1]),([3,12],0,[6,2,3,0,1,4,5]),([4,10],2,[0,1,6,4,2,3,5]),([5,8],2,[1,0,6,5,3,2,4]),([5,10],0,[6,1,3,0,2,4,5]),([5,12],1,[1,6,0,3,5,4,2]),([10,12],1,[0,6,1,2,5,4,3])]
private def entc4_7_code6 : List Entry := [([0,3],2,[4,0,1,2,3,6,5]),([1,2],3,[0,2,6,5,1,4,3]),([1,3],5,[1,3,6,4,2,0,5]),([1,8],2,[1,0,5,6,4,2,3]),([1,10],5,[0,6,2,1,4,5,3]),([2,3],5,[0,2,6,4,3,1,5]),([2,4],2,[0,1,5,6,4,3,2]),([2,5],5,[1,6,3,0,4,5,2]),([3,3],7,[6,2,3,0,1,4,5]),([3,4],0,[1,0,6,5,3,2,4]),([3,5],4,[1,3,6,5,0,4,2]),([3,8],0,[0,1,6,5,2,3,4]),([3,10],4,[0,2,6,5,1,4,3]),([4,10],1,[0,1,4,6,5,2,3]),([5,8],1,[1,0,5,6,4,3,2]),([5,10],4,[6,0,1,2,3,5,4])]
private def entc4_7_code7 : List Entry := [([1,4],5,[4,5,3,1,6,2,0]),([1,8],5,[4,5,2,1,6,3,0]),([1,12],7,[1,4,6,5,0,2,3]),([2,4],5,[4,5,3,0,6,2,1]),([2,8],5,[4,5,2,0,6,3,1]),([2,12],7,[0,4,6,5,1,2,3]),([3,4],7,[3,5,6,4,2,0,1]),([3,8],7,[2,5,6,4,3,0,1]),([3,12],6,[6,2,3,0,1,4,5])]
private def entc4_7_code3 : List Entry := [([0,3,5],1,[3,0,1,2,5,4,6]),([1,2,4],2,[0,4,5,2,1,3,6]),([1,2,5],5,[2,4,0,3,1,6,5]),([1,3,4],5,[1,5,0,3,2,6,4]),([1,3,5],7,[3,1,2,5,4,0,6]),([2,3,4],1,[0,3,2,5,6,1,4]),([2,3,5],4,[2,0,3,6,4,1,5]),([2,4,5],1,[0,4,1,3,6,2,5]),([2,5,5],7,[0,1,3,6,2,4,5]),([3,3,4],7,[0,2,5,6,1,3,4]),([3,3,5],6,[2,0,6,3,4,1,5]),([3,4,5],4,[1,0,4,6,5,2,3]),([3,5,5],6,[1,0,6,4,5,2,3])]
private def entc4_7_code4 : List Entry := [([1,2,4],0,[5,3,4,1,0,2,6]),([1,3,4],4,[5,1,3,0,4,6,2]),([2,3,4],4,[5,0,3,1,4,6,2]),([3,3,4],6,[5,3,4,0,1,2,6])]
private def entc4_8_code8 : List Entry := [([1,24],2,[1,5,7,2,3,6,0,4]),([2,20],2,[0,5,7,3,2,6,1,4]),([3,16],2,[2,6,7,3,0,5,4,1]),([3,20],0,[3,7,1,4,6,5,0,2]),([3,24],0,[2,7,0,4,6,5,1,3]),([4,10],2,[0,5,7,4,1,6,2,3]),([5,8],2,[1,6,7,4,0,5,3,2]),([5,10],0,[4,7,2,3,6,5,0,1]),([5,24],0,[1,7,0,3,6,5,2,4]),([10,20],0,[0,7,1,2,6,5,3,4])]
private def entc4_8_code5 : List Entry := [([1,10,12],2,[0,1,2,4,7,6,5,3]),([2,5,12],2,[0,1,4,3,6,7,2,5]),([3,4,10],2,[0,2,5,3,6,7,1,4]),([3,5,8],2,[1,3,6,2,5,7,0,4]),([3,5,10],0,[2,3,4,7,6,0,5,1]),([3,5,12],0,[1,3,5,7,6,0,4,2]),([3,10,12],0,[0,2,5,7,6,1,4,3]),([5,10,12],0,[0,1,6,7,5,2,4,3])]
private def entc4_8_code6 : List Entry := [([3,4,10],0,[0,5,1,6,7,2,3,4]),([3,5,8],0,[1,6,0,5,7,3,2,4]),([3,5,10],1,[0,2,7,6,1,4,3,5])]
private def entc4_8_code7 : List Entry := []
private def entc4_9_code8 : List Entry := []
private def entc5_12_code19 : List Entry := [([3,48,194],7,[0,9,2,3,11,8,1,10,4,5,6,7]),([3,49,192],7,[1,10,2,3,11,8,0,9,6,7,4,5]),([3,49,194],8,[2,8,11,3,4,6,10,9,0,1,5,7]),([7,33,192],5,[1,10,3,9,11,4,2,0,7,8,6,5]),([7,33,194],9,[3,11,9,4,7,1,5,8,0,10,6,2]),([7,41,192],11,[10,11,4,1,0,2,5,3,9,6,8,7]),([7,41,194],3,[4,11,2,0,5,6,10,1,9,3,8,7]),([7,48,130],5,[0,9,3,10,11,6,2,1,5,8,4,7]),([7,48,138],11,[9,11,6,0,1,2,7,3,10,4,8,5]),([7,48,194],6,[0,3,11,9,1,10,5,2,7,4,8,6]),([7,49,130],9,[3,11,10,6,5,0,7,8,1,9,4,2]),([7,49,138],3,[6,11,2,1,7,4,9,0,10,3,8,5]),([7,49,192],6,[1,3,11,10,0,9,7,2,5,6,8,4]),([7,49,194],0,[3,11,5,7,0,1,8,10,9,4,6,2]),([11,17,192],5,[1,10,2,9,11,5,3,0,6,8,7,4]),([11,17,194],9,[2,11,9,5,6,1,4,8,0,10,7,3]),([11,21,192],11,[10,11,5,1,0,3,4,2,9,7,8,6]),([11,21,194],3,[5,11,3,0,4,7,10,1,9,2,8,6]),([11,48,66],5,[0,9,2,10,11,7,3,1,4,8,5,6]),([11,48,70],11,[9,11,7,0,1,3,6,2,10,5,8,4]),([11,48,194],6,[0,2,11,9,1,10,4,3,6,5,8,7]),([11,49,66],9,[2,11,10,7,4,0,6,8,1,9,5,3]),([11,49,70],3,[7,11,3,1,6,5,9,0,10,2,8,4]),([11,49,192],6,[1,2,11,10,0,9,6,3,4,7,8,5]),([11,49,194],0,[2,11,4,6,0,1,8,10,9,5,7,3])]
private def entc5_12_code20 : List Entry := []
private def entc5_12_code18 : List Entry := [([3,68,138],10,[9,11,5,0,4,3,8,2,1,7,10,6]),([3,69,136],10,[10,11,4,1,5,2,8,3,0,6,9,7]),([3,69,138],7,[2,3,8,11,4,5,7,6,10,0,9,1]),([3,69,140],5,[1,3,11,5,4,8,9,7,0,6,10,2]),([3,76,138],5,[0,2,11,4,5,8,10,6,1,7,9,3]),([5,34,140],10,[9,11,6,0,4,3,8,1,2,7,10,5]),([5,35,136],10,[10,11,4,2,6,1,8,3,0,5,9,7]),([5,35,138],5,[2,3,11,6,4,8,9,7,0,5,10,1]),([5,35,140],7,[1,3,8,11,4,6,7,5,10,0,9,2]),([5,42,140],5,[0,1,11,4,6,8,10,5,2,7,9,3]),([10,17,76],10,[9,11,7,1,5,2,8,0,3,6,10,4]),([10,19,68],10,[10,11,5,3,7,0,8,2,1,4,9,6]),([10,19,69],5,[2,3,7,11,8,5,6,9,4,1,0,10]),([10,19,76],7,[0,2,8,11,5,7,6,4,10,1,9,3]),([10,21,76],5,[0,1,5,11,8,7,4,10,6,3,2,9]),([12,17,42],10,[9,11,7,2,6,1,8,0,3,5,10,4]),([12,19,42],5,[0,2,6,11,8,7,4,10,5,3,1,9]),([12,21,34],10,[10,11,6,3,7,0,8,1,2,4,9,5]),([12,21,35],5,[1,3,7,11,8,6,5,9,4,2,0,10]),([12,21,42],7,[0,1,8,11,6,7,5,4,10,2,9,3]),([17,42,76],7,[7,11,1,2,8,0,3,4,10,9,5,6]),([17,42,140],5,[6,11,2,0,8,1,5,3,9,4,10,7]),([17,76,138],5,[5,11,1,0,8,2,6,3,9,4,10,7]),([19,42,68],5,[7,11,3,2,10,0,4,1,8,6,9,5]),([19,42,69],4,[2,11,7,3,6,8,4,1,9,0,5,10]),([19,42,76],6,[2,11,7,0,4,6,3,9,1,8,5,10]),([19,42,140],4,[0,11,6,2,4,9,5,3,10,1,7,8]),([19,68,138],7,[5,11,0,3,9,2,1,6,10,8,4,7]),([19,69,136],5,[5,11,1,3,10,2,6,0,9,7,8,4]),([19,69,138],6,[3,11,5,2,6,7,1,8,0,9,4,10]),([19,69,140],4,[1,5,11,3,9,7,0,6,4,10,8,2]),([19,76,138],6,[0,11,5,2,6,4,1,10,3,9,7,8]),([21,34,76],5,[7,11,3,1,9,0,4,2,8,5,10,6]),([21,34,140],7,[6,11,0,3,9,1,2,5,10,8,4,7]),([21,35,76],4,[1,11,7,3,5,8,4,2,10,0,6,9]),([21,35,136],5,[6,11,2,3,10,1,5,0,9,7,8,4]),([21,35,138],4,[2,6,11,3,9,7,0,5,4,10,8,1]),([21,35,140],6,[3,11,6,1,5,7,2,8,0,9,4,10]),([21,42,76],6,[1,11,7,0,4,5,3,10,2,8,6,9]),([21,42,140],6,[0,11,6,1,5,4,2,10,3,9,7,8]),([21,76,138],4,[0,11,5,1,4,9,6,3,10,2,7,8]),([34,69,140],5,[4,11,0,1,8,3,7,2,10,5,9,6]),([35,68,138],5,[4,11,0,2,9,3,7,1,10,6,8,5]),([35,69,136],7,[4,11,1,2,10,3,0,7,9,8,5,6]),([35,69,138],6,[2,11,4,3,7,6,0,8,1,10,5,9]),([35,69,140],6,[1,11,4,3,7,5,0,9,2,10,6,8]),([35,76,138],4,[0,4,11,2,10,6,1,7,5,9,8,3]),([42,69,140],4,[0,4,11,1,10,5,2,7,6,8,9,3])]
private def entc5_12_code16 : List Entry := [([10,21,36,88],6,[0,9,1,7,10,4,3,2,8,11,6,5]),([10,21,38,80],6,[0,10,3,7,9,2,1,4,8,11,5,6]),([10,21,38,88],0,[0,7,2,4,10,9,11,1,3,5,6,8]),([11,20,34,88],6,[0,9,2,8,10,3,4,1,7,11,6,5]),([11,20,38,72],6,[0,10,4,8,9,1,2,3,7,11,5,6]),([11,20,38,88],0,[0,8,1,3,10,9,11,2,4,5,6,7]),([11,21,34,80],6,[9,10,3,2,0,7,8,4,1,6,5,11]),([11,21,34,88],0,[2,9,0,10,4,7,1,11,5,3,8,6]),([11,21,36,72],6,[9,10,4,1,0,8,7,3,2,6,5,11]),([11,21,36,88],0,[1,9,0,10,3,8,2,11,5,4,7,6]),([11,21,38,72],0,[4,10,0,9,2,7,3,11,6,1,8,5]),([11,21,38,80],0,[3,10,0,9,1,8,4,11,6,2,7,5]),([11,21,38,88],1,[0,11,3,4,1,2,9,10,6,5,8,7])]
private def entc5_12_code11 : List Entry := [([7,20,41,72],4,[0,10,1,8,5,3,2,9,11,4,7,6]),([7,20,41,74],3,[0,8,5,3,1,10,11,7,4,6,2,9]),([7,21,41,72],3,[1,10,2,9,8,0,6,4,11,7,3,5]),([7,21,41,74],2,[0,11,4,2,5,1,3,10,6,9,7,8]),([11,21,40,68],4,[0,10,1,9,4,2,3,8,11,5,7,6]),([11,21,40,70],3,[0,9,4,2,1,10,11,7,5,6,3,8]),([11,21,41,68],3,[1,10,3,8,9,0,6,5,11,7,2,4]),([11,21,41,70],2,[0,11,5,3,4,1,2,10,6,8,7,9])]
private def entc5_12_code10 : List Entry := [([3,40,52,81],5,[1,8,0,2,3,7,10,9,11,4,5,6]),([3,42,52,81],9,[0,3,2,7,11,1,6,4,9,8,5,10]),([5,42,48,73],5,[2,9,0,1,4,7,10,8,11,3,5,6]),([5,42,52,73],9,[0,4,1,7,11,2,6,3,8,9,5,10]),([7,10,48,81],5,[2,9,8,0,5,3,1,10,4,6,11,7]),([7,10,52,81],9,[0,3,8,5,6,9,11,4,1,2,7,10]),([7,11,48,81],11,[2,3,5,9,1,10,11,0,8,7,4,6]),([7,11,52,81],3,[3,5,1,10,7,11,9,2,0,8,6,4]),([7,20,40,73],5,[1,9,8,0,5,4,2,10,3,6,11,7]),([7,20,42,73],9,[0,4,8,5,6,9,11,3,2,1,7,10]),([7,21,40,73],11,[1,4,5,9,2,10,11,0,8,7,3,6]),([7,21,42,73],3,[4,5,2,10,7,11,9,1,0,8,6,3]),([7,40,52,65],7,[1,8,0,10,3,4,9,2,11,5,6,7]),([7,40,52,73],6,[0,8,1,4,2,6,9,11,10,3,7,5]),([7,40,52,81],6,[0,1,8,3,9,11,2,6,10,4,5,7]),([7,42,48,65],7,[2,9,0,10,4,3,8,1,11,5,6,7]),([7,42,48,73],6,[0,2,9,4,8,11,1,6,10,3,5,7]),([7,42,48,81],6,[0,9,2,3,1,6,8,11,10,4,7,5]),([7,42,52,65],8,[0,3,4,10,6,11,9,1,8,2,7,5]),([7,42,52,73],0,[0,4,6,11,8,2,3,9,1,7,5,10]),([7,42,52,81],0,[0,3,6,11,9,1,4,8,2,7,5,10]),([11,40,52,81],4,[0,1,8,2,11,4,9,10,6,3,5,7]),([11,42,52,81],3,[0,2,11,4,8,1,6,5,3,7,9,10]),([21,42,48,73],4,[0,2,9,1,11,3,8,10,6,4,5,7]),([21,42,52,73],3,[0,1,11,3,9,2,6,5,4,7,8,10])]
private def entc5_12_code14 : List Entry := []
private def entc5_12_code15 : List Entry := []
private def entc5_12_code12 : List Entry := [([6,9,52,88],11,[1,7,0,8,9,10,3,6,2,5,11,4]),([6,11,52,88],3,[0,7,10,9,3,5,1,8,2,6,11,4]),([7,9,52,88],3,[1,8,9,10,2,6,0,7,3,5,11,4]),([7,11,52,88],2,[0,1,2,11,10,3,9,5,6,4,8,7])]
private def entc5_12_code17 : List Entry := []
private def entc5_12_code13 : List Entry := []
private def entc5_12_code9 : List Entry := [([5,10,82,97],10,[4,5,8,7,1,0,2,3,6,11,10,9]),([5,14,82,97],5,[1,5,7,3,4,0,11,6,10,9,2,8]),([5,18,42,97],10,[3,6,8,7,1,0,2,4,5,11,10,9]),([5,22,42,97],5,[1,6,7,4,3,0,11,5,10,9,2,8]),([5,42,82,97],7,[1,2,3,4,7,0,10,11,5,6,9,8]),([6,9,81,98],10,[4,5,8,7,0,1,2,3,6,11,10,9]),([6,13,81,98],5,[0,5,7,3,4,1,11,6,10,9,2,8]),([6,17,41,98],10,[3,6,8,7,0,1,2,4,5,11,10,9]),([6,21,41,98],5,[0,6,7,4,3,1,11,5,10,9,2,8]),([6,41,81,98],7,[0,2,3,4,7,1,10,11,5,6,9,8]),([9,14,81,98],5,[1,4,7,2,5,0,11,6,9,10,3,8]),([9,22,34,81],10,[2,6,9,7,1,0,3,5,4,11,10,8]),([9,22,42,81],5,[1,6,7,5,2,0,11,4,10,8,3,9]),([9,22,81,98],7,[1,3,2,5,7,0,9,11,4,6,10,8]),([10,13,82,97],5,[0,4,7,2,5,1,11,6,9,10,3,8]),([10,21,33,82],10,[2,6,9,7,0,1,3,5,4,11,10,8]),([10,21,41,82],5,[0,6,7,5,2,1,11,4,10,8,3,9]),([10,21,82,97],7,[0,3,2,5,7,1,9,11,4,6,10,8]),([13,14,81,98],11,[4,5,0,1,6,11,8,7,2,3,10,9]),([13,14,82,97],11,[4,5,1,0,6,11,7,8,2,3,10,9]),([13,18,42,65],10,[2,5,10,8,0,1,4,6,3,11,9,7]),([13,18,42,81],5,[0,5,8,6,2,1,11,3,9,7,4,10]),([13,18,42,97],7,[0,4,2,6,8,1,9,11,3,5,10,7]),([13,22,34,65],10,[3,4,10,9,0,1,5,6,2,11,8,7]),([13,22,34,81],7,[0,5,3,6,9,1,8,11,2,4,10,7]),([13,22,34,97],5,[0,4,9,6,3,1,11,2,8,7,5,10]),([13,22,42,65],7,[1,6,4,5,10,0,7,11,2,3,9,8]),([13,22,42,81],6,[5,6,1,0,11,8,7,3,4,10,9,2]),([13,22,42,97],6,[4,6,1,0,11,9,7,2,5,10,8,3]),([13,22,65,98],5,[1,3,9,5,4,0,11,2,7,8,6,10]),([13,22,81,98],6,[3,5,0,1,11,9,8,2,6,10,7,4]),([13,22,97,98],11,[3,4,0,1,2,11,10,9,5,6,8,7]),([13,42,65,82],5,[1,2,9,4,5,0,11,3,7,8,6,10]),([13,42,81,82],11,[2,5,0,1,3,11,10,9,4,6,8,7]),([13,42,82,97],6,[2,4,0,1,11,10,8,3,6,9,7,5]),([14,17,41,66],10,[2,5,10,8,1,0,4,6,3,11,9,7]),([14,17,41,82],5,[1,5,8,6,2,0,11,3,9,7,4,10]),([14,17,41,98],7,[1,4,2,6,8,0,9,11,3,5,10,7]),([14,21,33,66],10,[3,4,10,9,1,0,5,6,2,11,8,7]),([14,21,33,82],7,[1,5,3,6,9,0,8,11,2,4,10,7]),([14,21,33,98],5,[1,4,9,6,3,0,11,2,8,7,5,10]),([14,21,41,66],7,[0,6,4,5,10,1,7,11,2,3,9,8]),([14,21,41,82],6,[5,6,0,1,11,8,7,3,4,10,9,2]),([14,21,41,98],6,[4,6,0,1,11,9,7,2,5,10,8,3]),([14,21,66,97],5,[0,3,9,5,4,1,11,2,7,8,6,10]),([14,21,82,97],6,[3,5,1,0,11,9,8,2,6,10,7,4]),([14,21,97,98],11,[3,4,1,0,2,11,9,10,5,6,8,7]),([14,41,66,81],5,[0,2,9,4,5,1,11,3,7,8,6,10]),([14,41,81,82],11,[2,5,1,0,3,11,9,10,4,6,8,7]),([14,41,81,98],6,[2,4,1,0,11,10,8,3,6,9,7,5]),([17,22,41,98],5,[1,3,7,2,6,0,11,5,9,10,4,8]),([18,21,42,97],5,[0,3,7,2,6,1,11,5,9,10,4,8]),([21,22,41,98],11,[3,6,0,1,5,11,8,7,2,4,10,9]),([21,22,42,97],11,[3,6,1,0,5,11,7,8,2,4,10,9]),([21,33,42,82],5,[1,2,8,3,6,0,11,4,7,10,5,9]),([21,41,42,82],11,[2,6,0,1,4,11,9,8,3,5,10,7]),([21,42,82,97],6,[2,3,0,1,11,10,9,4,5,8,7,6]),([22,34,41,81],5,[0,2,8,3,6,1,11,4,7,10,5,9]),([22,41,42,81],11,[2,6,1,0,4,11,8,9,3,5,10,7]),([22,41,81,98],6,[2,3,1,0,11,10,9,4,5,8,7,6])]
private def entc5_13_code19 : List Entry := []
private def entc5_13_code20 : List Entry := []
private def entc5_13_code18 : List Entry := [([19,42,69,140],0,[0,4,11,12,6,1,9,2,5,7,10,3,8]),([21,35,76,138],0,[0,4,11,12,5,2,10,1,6,7,9,3,8])]
private theorem simcode0 : undirected code0 := by unfold undirected; decide +kernel
private theorem valcode0 : goodTable code0 tcode0=true := by decide +kernel
private theorem optcode0 (m : Fin (2^code0.length)) (hm : independent code0 m.val=true) : m.val∈ocode0 := by
  have eq : (List.range (2^code0.length)).filter (independent code0) = ocode0 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode1 : undirected code1 := by unfold undirected; decide +kernel
private theorem valcode1 : goodTable code1 tcode1=true := by decide +kernel
private theorem optcode1 (m : Fin (2^code1.length)) (hm : independent code1 m.val=true) : m.val∈ocode1 := by
  have eq : (List.range (2^code1.length)).filter (independent code1) = ocode1 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode2 : undirected code2 := by unfold undirected; decide +kernel
private theorem valcode2 : goodTable code2 tcode2=true := by decide +kernel
private theorem optcode2 (m : Fin (2^code2.length)) (hm : independent code2 m.val=true) : m.val∈ocode2 := by
  have eq : (List.range (2^code2.length)).filter (independent code2) = ocode2 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode3 : undirected code3 := by unfold undirected; decide +kernel
private theorem valcode3 : goodTable code3 tcode3=true := by decide +kernel
private theorem optcode3 (m : Fin (2^code3.length)) (hm : independent code3 m.val=true) : m.val∈ocode3 := by
  have eq : (List.range (2^code3.length)).filter (independent code3) = ocode3 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode4 : undirected code4 := by unfold undirected; decide +kernel
private theorem valcode4 : goodTable code4 tcode4=true := by decide +kernel
private theorem optcode4 (m : Fin (2^code4.length)) (hm : independent code4 m.val=true) : m.val∈ocode4 := by
  have eq : (List.range (2^code4.length)).filter (independent code4) = ocode4 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode5 : undirected code5 := by unfold undirected; decide +kernel
private theorem valcode5 : goodTable code5 tcode5=true := by decide +kernel
private theorem optcode5 (m : Fin (2^code5.length)) (hm : independent code5 m.val=true) : m.val∈ocode5 := by
  have eq : (List.range (2^code5.length)).filter (independent code5) = ocode5 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode6 : undirected code6 := by unfold undirected; decide +kernel
private theorem valcode6 : goodTable code6 tcode6=true := by decide +kernel
private theorem optcode6 (m : Fin (2^code6.length)) (hm : independent code6 m.val=true) : m.val∈ocode6 := by
  have eq : (List.range (2^code6.length)).filter (independent code6) = ocode6 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode7 : undirected code7 := by unfold undirected; decide +kernel
private theorem valcode7 : goodTable code7 tcode7=true := by decide +kernel
private theorem optcode7 (m : Fin (2^code7.length)) (hm : independent code7 m.val=true) : m.val∈ocode7 := by
  have eq : (List.range (2^code7.length)).filter (independent code7) = ocode7 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode8 : undirected code8 := by unfold undirected; decide +kernel
private theorem valcode8 : goodTable code8 tcode8=true := by decide +kernel
private theorem optcode8 (m : Fin (2^code8.length)) (hm : independent code8 m.val=true) : m.val∈ocode8 := by
  have eq : (List.range (2^code8.length)).filter (independent code8) = ocode8 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode9 : undirected code9 := by unfold undirected; decide +kernel
private theorem valcode9 : goodTable code9 tcode9=true := by decide +kernel
private theorem optcode9 (m : Fin (2^code9.length)) (hm : independent code9 m.val=true) : m.val∈ocode9 := by
  have eq : (List.range (2^code9.length)).filter (independent code9) = ocode9 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode10 : undirected code10 := by unfold undirected; decide +kernel
private theorem valcode10 : goodTable code10 tcode10=true := by decide +kernel
private theorem optcode10 (m : Fin (2^code10.length)) (hm : independent code10 m.val=true) : m.val∈ocode10 := by
  have eq : (List.range (2^code10.length)).filter (independent code10) = ocode10 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode11 : undirected code11 := by unfold undirected; decide +kernel
private theorem valcode11 : goodTable code11 tcode11=true := by decide +kernel
private theorem optcode11 (m : Fin (2^code11.length)) (hm : independent code11 m.val=true) : m.val∈ocode11 := by
  have eq : (List.range (2^code11.length)).filter (independent code11) = ocode11 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode12 : undirected code12 := by unfold undirected; decide +kernel
private theorem valcode12 : goodTable code12 tcode12=true := by decide +kernel
private theorem optcode12 (m : Fin (2^code12.length)) (hm : independent code12 m.val=true) : m.val∈ocode12 := by
  have eq : (List.range (2^code12.length)).filter (independent code12) = ocode12 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode13 : undirected code13 := by unfold undirected; decide +kernel
private theorem valcode13 : goodTable code13 tcode13=true := by decide +kernel
private theorem optcode13 (m : Fin (2^code13.length)) (hm : independent code13 m.val=true) : m.val∈ocode13 := by
  have eq : (List.range (2^code13.length)).filter (independent code13) = ocode13 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode14 : undirected code14 := by unfold undirected; decide +kernel
private theorem valcode14 : goodTable code14 tcode14=true := by decide +kernel
private theorem optcode14 (m : Fin (2^code14.length)) (hm : independent code14 m.val=true) : m.val∈ocode14 := by
  have eq : (List.range (2^code14.length)).filter (independent code14) = ocode14 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode15 : undirected code15 := by unfold undirected; decide +kernel
private theorem valcode15 : goodTable code15 tcode15=true := by decide +kernel
private theorem optcode15 (m : Fin (2^code15.length)) (hm : independent code15 m.val=true) : m.val∈ocode15 := by
  have eq : (List.range (2^code15.length)).filter (independent code15) = ocode15 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode16 : undirected code16 := by unfold undirected; decide +kernel
private theorem valcode16 : goodTable code16 tcode16=true := by decide +kernel
private theorem optcode16 (m : Fin (2^code16.length)) (hm : independent code16 m.val=true) : m.val∈ocode16 := by
  have eq : (List.range (2^code16.length)).filter (independent code16) = ocode16 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode17 : undirected code17 := by unfold undirected; decide +kernel
private theorem valcode17 : goodTable code17 tcode17=true := by decide +kernel
private theorem optcode17 (m : Fin (2^code17.length)) (hm : independent code17 m.val=true) : m.val∈ocode17 := by
  have eq : (List.range (2^code17.length)).filter (independent code17) = ocode17 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode18 : undirected code18 := by unfold undirected; decide +kernel
private theorem valcode18 : goodTable code18 tcode18=true := by decide +kernel
private theorem optcode18 (m : Fin (2^code18.length)) (hm : independent code18 m.val=true) : m.val∈ocode18 := by
  have eq : (List.range (2^code18.length)).filter (independent code18) = ocode18 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode19 : undirected code19 := by unfold undirected; decide +kernel
private theorem valcode19 : goodTable code19 tcode19=true := by decide +kernel
private theorem optcode19 (m : Fin (2^code19.length)) (hm : independent code19 m.val=true) : m.val∈ocode19 := by
  have eq : (List.range (2^code19.length)).filter (independent code19) = ocode19 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode20 : undirected code20 := by unfold undirected; decide +kernel
private theorem valcode20 : goodTable code20 tcode20=true := by decide +kernel
private theorem optcode20 (m : Fin (2^code20.length)) (hm : independent code20 m.val=true) : m.val∈ocode20 := by
  have eq : (List.range (2^code20.length)).filter (independent code20) = ocode20 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode21 : undirected code21 := by unfold undirected; decide +kernel
private theorem valcode21 : goodTable code21 tcode21=true := by decide +kernel
private theorem optcode21 (m : Fin (2^code21.length)) (hm : independent code21 m.val=true) : m.val∈ocode21 := by
  have eq : (List.range (2^code21.length)).filter (independent code21) = ocode21 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode22 : undirected code22 := by unfold undirected; decide +kernel
private theorem valcode22 : goodTable code22 tcode22=true := by decide +kernel
private theorem optcode22 (m : Fin (2^code22.length)) (hm : independent code22 m.val=true) : m.val∈ocode22 := by
  have eq : (List.range (2^code22.length)).filter (independent code22) = ocode22 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode23 : undirected code23 := by unfold undirected; decide +kernel
private theorem valcode23 : goodTable code23 tcode23=true := by decide +kernel
private theorem optcode23 (m : Fin (2^code23.length)) (hm : independent code23 m.val=true) : m.val∈ocode23 := by
  have eq : (List.range (2^code23.length)).filter (independent code23) = ocode23 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode24 : undirected code24 := by unfold undirected; decide +kernel
private theorem valcode24 : goodTable code24 tcode24=true := by decide +kernel
private theorem optcode24 (m : Fin (2^code24.length)) (hm : independent code24 m.val=true) : m.val∈ocode24 := by
  have eq : (List.range (2^code24.length)).filter (independent code24) = ocode24 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode25 : undirected code25 := by unfold undirected; decide +kernel
private theorem valcode25 : goodTable code25 tcode25=true := by decide +kernel
private theorem optcode25 (m : Fin (2^code25.length)) (hm : independent code25 m.val=true) : m.val∈ocode25 := by
  have eq : (List.range (2^code25.length)).filter (independent code25) = ocode25 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode26 : undirected code26 := by unfold undirected; decide +kernel
private theorem valcode26 : goodTable code26 tcode26=true := by decide +kernel
private theorem optcode26 (m : Fin (2^code26.length)) (hm : independent code26 m.val=true) : m.val∈ocode26 := by
  have eq : (List.range (2^code26.length)).filter (independent code26) = ocode26 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode27 : undirected code27 := by unfold undirected; decide +kernel
private theorem valcode27 : goodTable code27 tcode27=true := by decide +kernel
private theorem optcode27 (m : Fin (2^code27.length)) (hm : independent code27 m.val=true) : m.val∈ocode27 := by
  have eq : (List.range (2^code27.length)).filter (independent code27) = ocode27 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode28 : undirected code28 := by unfold undirected; decide +kernel
private theorem valcode28 : goodTable code28 tcode28=true := by decide +kernel
private theorem optcode28 (m : Fin (2^code28.length)) (hm : independent code28 m.val=true) : m.val∈ocode28 := by
  have eq : (List.range (2^code28.length)).filter (independent code28) = ocode28 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode29 : undirected code29 := by unfold undirected; decide +kernel
private theorem valcode29 : goodTable code29 tcode29=true := by decide +kernel
private theorem optcode29 (m : Fin (2^code29.length)) (hm : independent code29 m.val=true) : m.val∈ocode29 := by
  have eq : (List.range (2^code29.length)).filter (independent code29) = ocode29 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode30 : undirected code30 := by unfold undirected; decide +kernel
private theorem valcode30 : goodTable code30 tcode30=true := by decide +kernel
private theorem optcode30 (m : Fin (2^code30.length)) (hm : independent code30 m.val=true) : m.val∈ocode30 := by
  have eq : (List.range (2^code30.length)).filter (independent code30) = ocode30 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode31 : undirected code31 := by unfold undirected; decide +kernel
private theorem valcode31 : goodTable code31 tcode31=true := by decide +kernel
private theorem optcode31 (m : Fin (2^code31.length)) (hm : independent code31 m.val=true) : m.val∈ocode31 := by
  have eq : (List.range (2^code31.length)).filter (independent code31) = ocode31 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode32 : undirected code32 := by unfold undirected; decide +kernel
private theorem valcode32 : goodTable code32 tcode32=true := by decide +kernel
private theorem optcode32 (m : Fin (2^code32.length)) (hm : independent code32 m.val=true) : m.val∈ocode32 := by
  have eq : (List.range (2^code32.length)).filter (independent code32) = ocode32 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem simcode33 : undirected code33 := by unfold undirected; decide +kernel
private theorem valcode33 : goodTable code33 tcode33=true := by decide +kernel
private theorem optcode33 (m : Fin (2^code33.length)) (hm : independent code33 m.val=true) : m.val∈ocode33 := by
  have eq : (List.range (2^code33.length)).filter (independent code33) = ocode33 := by decide +kernel
  exact eq ▸ List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt,hm⟩
private theorem checkc2_1_code0 : (entc2_1_code0).all (valid code0 c2_1)=true := by decide +kernel
private theorem devc2_1_code0 : deviation 2 0 tcode0 ocode0 (entc2_1_code0.map Prod.fst) 0 0 [(0,0)] []=false := by decide +kernel
private theorem checkc2_2_code0 : (entc2_2_code0).all (valid code0 c2_2)=true := by decide +kernel
private theorem devc2_2_code0 : deviation 2 0 tcode0 ocode0 (entc2_2_code0.map Prod.fst) 1 0 [(0,0)] []=false := by decide +kernel
private theorem checkc3_3_code2 : (entc3_3_code2).all (valid code2 c3_3)=true := by decide +kernel
private theorem devc3_3_code2 : deviation 3 3 tcode2 ocode2 (entc3_3_code2.map Prod.fst) 0 0 [(3,0)] []=false := by decide +kernel
private theorem checkc3_3_code1 : (entc3_3_code1).all (valid code1 c3_3)=true := by decide +kernel
private theorem devc3_3_code1 : deviation 3 1 tcode1 ocode1 (entc3_3_code1.map Prod.fst) 1 0 [(1,0)] []=false := by decide +kernel
private theorem checkc3_3_code0 : (entc3_3_code0).all (valid code0 c3_3)=true := by decide +kernel
private theorem devc3_3_code0 : deviation 3 0 tcode0 ocode0 (entc3_3_code0.map Prod.fst) 2 0 [(0,0)] []=false := by decide +kernel
private theorem checkc3_4_code2 : (entc3_4_code2).all (valid code2 c3_4)=true := by decide +kernel
private theorem devc3_4_code2 : deviation 3 3 tcode2 ocode2 (entc3_4_code2.map Prod.fst) 1 0 [(3,0)] []=false := by decide +kernel
private theorem checkc3_4_code1 : (entc3_4_code1).all (valid code1 c3_4)=true := by decide +kernel
private theorem devc3_4_code1 : deviation 3 1 tcode1 ocode1 (entc3_4_code1.map Prod.fst) 2 0 [(1,0)] []=false := by decide +kernel
private theorem checkc3_5_code2 : (entc3_5_code2).all (valid code2 c3_5)=true := by decide +kernel
private theorem devc3_5_code2 : deviation 3 3 tcode2 ocode2 (entc3_5_code2.map Prod.fst) 2 0 [(3,0)] []=false := by decide +kernel
private theorem checkc4_7_code8 : (entc4_7_code8).all (valid code8 c4_7)=true := by decide +kernel
private theorem devc4_7_code8 : deviation 4 31 tcode8 ocode8 (entc4_7_code8.map Prod.fst) 1 0 [(31,0)] []=false := by decide +kernel
private theorem checkc4_7_code5 : (entc4_7_code5).all (valid code5 c4_7)=true := by decide +kernel
private theorem devc4_7_code5 : deviation 4 15 tcode5 ocode5 (entc4_7_code5.map Prod.fst) 2 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_7_code6 : (entc4_7_code6).all (valid code6 c4_7)=true := by decide +kernel
private theorem devc4_7_code6 : deviation 4 15 tcode6 ocode6 (entc4_7_code6.map Prod.fst) 2 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_7_code7 : (entc4_7_code7).all (valid code7 c4_7)=true := by decide +kernel
private theorem devc4_7_code7 : deviation 4 15 tcode7 ocode7 (entc4_7_code7.map Prod.fst) 2 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_7_code3 : (entc4_7_code3).all (valid code3 c4_7)=true := by decide +kernel
private theorem devc4_7_code3 : deviation 4 7 tcode3 ocode3 (entc4_7_code3.map Prod.fst) 3 0 [(7,0)] []=false := by decide +kernel
private theorem checkc4_7_code4 : (entc4_7_code4).all (valid code4 c4_7)=true := by decide +kernel
private theorem devc4_7_code4 : deviation 4 7 tcode4 ocode4 (entc4_7_code4.map Prod.fst) 3 0 [(7,0)] []=false := by decide +kernel
private theorem checkc4_8_code8 : (entc4_8_code8).all (valid code8 c4_8)=true := by decide +kernel
private theorem devc4_8_code8 : deviation 4 31 tcode8 ocode8 (entc4_8_code8.map Prod.fst) 2 0 [(31,0)] []=false := by decide +kernel
private theorem checkc4_8_code5 : (entc4_8_code5).all (valid code5 c4_8)=true := by decide +kernel
private theorem devc4_8_code5 : deviation 4 15 tcode5 ocode5 (entc4_8_code5.map Prod.fst) 3 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_8_code6 : (entc4_8_code6).all (valid code6 c4_8)=true := by decide +kernel
private theorem devc4_8_code6 : deviation 4 15 tcode6 ocode6 (entc4_8_code6.map Prod.fst) 3 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_8_code7 : (entc4_8_code7).all (valid code7 c4_8)=true := by decide +kernel
private theorem devc4_8_code7 : deviation 4 15 tcode7 ocode7 (entc4_8_code7.map Prod.fst) 3 0 [(15,0)] []=false := by decide +kernel
private theorem checkc4_9_code8 : (entc4_9_code8).all (valid code8 c4_9)=true := by decide +kernel
private theorem devc4_9_code8 : deviation 4 31 tcode8 ocode8 (entc4_9_code8.map Prod.fst) 3 0 [(31,0)] []=false := by decide +kernel
private theorem checkc5_12_code19 : (entc5_12_code19).all (valid code19 c5_12)=true := by decide +kernel
private theorem devc5_12_code19 : deviation 5 255 tcode19 ocode19 (entc5_12_code19.map Prod.fst) 3 0 [(255,0)] []=false := by decide +kernel
private theorem checkc5_12_code20 : (entc5_12_code20).all (valid code20 c5_12)=true := by decide +kernel
private theorem devc5_12_code20 : deviation 5 255 tcode20 ocode20 (entc5_12_code20.map Prod.fst) 3 0 [(255,0)] []=false := by decide +kernel
private theorem checkc5_12_code18 : (entc5_12_code18).all (valid code18 c5_12)=true := by decide +kernel
private theorem devc5_12_code18 : deviation 5 255 tcode18 ocode18 (entc5_12_code18.map Prod.fst) 3 0 [(255,0)] []=false := by decide +kernel
private theorem checkc5_12_code16 : (entc5_12_code16).all (valid code16 c5_12)=true := by decide +kernel
private theorem devc5_12_code16 : deviation 5 127 tcode16 ocode16 (entc5_12_code16.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code11 : (entc5_12_code11).all (valid code11 c5_12)=true := by decide +kernel
private theorem devc5_12_code11 : deviation 5 127 tcode11 ocode11 (entc5_12_code11.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code10 : (entc5_12_code10).all (valid code10 c5_12)=true := by decide +kernel
private theorem devc5_12_code10 : deviation 5 127 tcode10 ocode10 (entc5_12_code10.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code14 : (entc5_12_code14).all (valid code14 c5_12)=true := by decide +kernel
private theorem devc5_12_code14 : deviation 5 127 tcode14 ocode14 (entc5_12_code14.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code15 : (entc5_12_code15).all (valid code15 c5_12)=true := by decide +kernel
private theorem devc5_12_code15 : deviation 5 127 tcode15 ocode15 (entc5_12_code15.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code12 : (entc5_12_code12).all (valid code12 c5_12)=true := by decide +kernel
private theorem devc5_12_code12 : deviation 5 127 tcode12 ocode12 (entc5_12_code12.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code17 : (entc5_12_code17).all (valid code17 c5_12)=true := by decide +kernel
private theorem devc5_12_code17 : deviation 5 127 tcode17 ocode17 (entc5_12_code17.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code13 : (entc5_12_code13).all (valid code13 c5_12)=true := by decide +kernel
private theorem devc5_12_code13 : deviation 5 127 tcode13 ocode13 (entc5_12_code13.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_12_code9 : (entc5_12_code9).all (valid code9 c5_12)=true := by decide +kernel
private theorem devc5_12_code9 : deviation 5 127 tcode9 ocode9 (entc5_12_code9.map Prod.fst) 4 0 [(127,0)] []=false := by decide +kernel
private theorem checkc5_13_code19 : (entc5_13_code19).all (valid code19 c5_13)=true := by decide +kernel
private theorem devc5_13_code19 : deviation 5 255 tcode19 ocode19 (entc5_13_code19.map Prod.fst) 4 0 [(255,0)] []=false := by decide +kernel
private theorem checkc5_13_code20 : (entc5_13_code20).all (valid code20 c5_13)=true := by decide +kernel
private theorem devc5_13_code20 : deviation 5 255 tcode20 ocode20 (entc5_13_code20.map Prod.fst) 4 0 [(255,0)] []=false := by decide +kernel
private theorem checkc5_13_code18 : (entc5_13_code18).all (valid code18 c5_13)=true := by decide +kernel
private theorem devc5_13_code18 : deviation 5 255 tcode18 ocode18 (entc5_13_code18.map Prod.fst) 4 0 [(255,0)] []=false := by decide +kernel
private def fcode33 : List Nat := [7,11,21,25,35,37,38,39,41,42,43,67,69,70,71,81,84,85,131,137,138,139,145,152,153,193,194,195,208,209,261,265,273,276,277,280,281,289,292,293,296,297,522,546,552,554,578,642,648,650,704,706,1030,1058,1060,1062,1090,1092,1094,1284,1312,1316,1538,1568,1570,1600,1602,2072,2088,2184,2192,2200,2312,2320,2328,2336,2344,2568,2592,2600,2688,2696,3104,3328,3360,3584,3616,4116,4164,4176,4180,4240,4288,4304,4356,4368,4372,4672,4736,4800,5124,5184,5188,5376,5380,5632,5696,6160,6272,6288,6400,6416,6656,6784,7168,7424,7680]
private theorem eqcode33 : (ocode33.filter (fun m => decide (4 ≤ mass code33.length m+1)))=fcode33 := by decide +kernel
private theorem endc6_18_code33 : search 6 8191 tcode33 fcode33 4 0 [(8191,0)]=false := by decide +kernel
private def fcode30 : List Nat := [15,23,43,51,77,149,197,297,329,449,534,660,708,1066,1320,1352,2098,2578,2704,3106,3360,3586]
private theorem eqcode30 : (ocode30.filter (fun m => decide (5 ≤ mass code30.length m+1)))=fcode30 := by decide +kernel
private theorem endc6_18_code30 : search 6 4095 tcode30 fcode30 5 0 [(4095,0)]=false := by decide +kernel
private def fcode31 : List Nat := [15,23,43,51,77,177,270,332,562,688,1348,1680,2376,2720,3264,3392,3712,3840]
private theorem eqcode31 : (ocode31.filter (fun m => decide (5 ≤ mass code31.length m+1)))=fcode31 := by decide +kernel
private theorem endc6_18_code31 : search 6 4095 tcode31 fcode31 5 0 [(4095,0)]=false := by decide +kernel
private def fcode32 : List Nat := [15,23,43,83,99,141,149,298,354,652,808,1172,1668,2400,2848,3152,3216,3392,3712,3840]
private theorem eqcode32 : (ocode32.filter (fun m => decide (5 ≤ mass code32.length m+1)))=fcode32 := by decide +kernel
private theorem endc6_18_code32 : search 6 4095 tcode32 fcode32 5 0 [(4095,0)]=false := by decide +kernel
private def fcode24 : List Nat := [15,27,39,77,89,142,166,293,325,420,538,600,650,1105,1313,1345,1616,2210,2464,2578,2690,3360,3600]
private theorem eqcode24 : (ocode24.filter (fun m => decide (5 ≤ mass code24.length m+1)))=fcode24 := by decide +kernel
private theorem endc6_18_code24 : search 6 4095 tcode24 fcode24 5 0 [(4095,0)]=false := by decide +kernel
private def fcode28 : List Nat := [15,27,45,57,71,142,198,293,305,325,531,579,706,785,833,1050,1080,1162,1554,1666,2092,2188,2244,2340,2372,3112,3208]
private theorem eqcode28 : (ocode28.filter (fun m => decide (5 ≤ mass code28.length m+1)))=fcode28 := by decide +kernel
private theorem endc6_18_code28 : search 6 4095 tcode28 fcode28 5 0 [(4095,0)]=false := by decide +kernel
private def fcode23 : List Nat := [15,75,106,135,149,195,209,226,240,269,277,526,554,780,1097,1105,1128,1136,1289,1297,1576,1800,2182,2196,2210,2224,2324,2566,2594,2820]
private theorem eqcode23 : (ocode23.filter (fun m => decide (5 ≤ mass code23.length m+1)))=fcode23 := by decide +kernel
private theorem endc6_18_code23 : search 6 4095 tcode23 fcode23 5 0 [(4095,0)]=false := by decide +kernel
private def fcode29 : List Nat := [23,27,43,71,99,149,153,169,278,282,326,581,609,645,673,1066,1122,1290,1346,1632,2196,2200,2324,2328,2692,3336]
private theorem eqcode29 : (ocode29.filter (fun m => decide (5 ≤ mass code29.length m+1)))=fcode29 := by decide +kernel
private theorem endc6_18_code29 : search 6 4095 tcode29 fcode29 5 0 [(4095,0)]=false := by decide +kernel
private def fcode27 : List Nat := [71,75,85,89,135,139,166,170,277,389,420,537,649,680,785,897,928,1062,1094,1108,1300,1316,2090,2122,2136,2584,2600,3106,3138,3152]
private theorem eqcode27 : (ocode27.filter (fun m => decide (5 ≤ mass code27.length m+1)))=fcode27 := by decide +kernel
private theorem endc6_18_code27 : search 6 4095 tcode27 fcode27 5 0 [(4095,0)]=false := by decide +kernel
private def fcode26 : List Nat := [51,53,83,163,195,202,277,337,549,673,773,780,1098,1106,1292,1300,1352,1360,2186,2210,2572,2596,2696,2720,3082,3084]
private theorem eqcode26 : (ocode26.filter (fun m => decide (5 ≤ mass code26.length m+1)))=fcode26 := by decide +kernel
private theorem endc6_18_code26 : search 6 4095 tcode26 fcode26 5 0 [(4095,0)]=false := by decide +kernel
private def fcode25 : List Nat := [51,53,83,149,209,291,323,330,645,652,705,712,833,840,1074,1076,1164,1172,2314,2338,2572,2824,3082,3084,3106,3108]
private theorem eqcode25 : (ocode25.filter (fun m => decide (5 ≤ mass code25.length m+1)))=fcode25 := by decide +kernel
private theorem endc6_18_code25 : search 6 4095 tcode25 fcode25 5 0 [(4095,0)]=false := by decide +kernel
private def fcode21 : List Nat := [101,154,269,270,281,282,293,294,593,609,658,674,720,736,785,786,801,802,1037,1049,1093,1105,1176,1232,2062,2086,2148,2186,2210,2272,3084,3140,3208,3264]
private theorem eqcode21 : (ocode21.filter (fun m => decide (5 ≤ mass code21.length m+1)))=fcode21 := by decide +kernel
private theorem endc6_18_code21 : search 6 4095 tcode21 fcode21 5 0 [(4095,0)]=false := by decide +kernel
private def fcode22 : List Nat := [53,54,57,58,85,86,153,154,209,210,293,297,550,554,804,808,1093,1217,1285,1796,2186,2242,2570,2824,3264,3840]
private theorem eqcode22 : (ocode22.filter (fun m => decide (5 ≤ mass code22.length m+1)))=fcode22 := by decide +kernel
private theorem endc6_18_code22 : search 6 4095 tcode22 fcode22 5 0 [(4095,0)]=false := by decide +kernel
private theorem classifyc1_0 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 1) (size : s.card=0) : Classified G s c1_0 := by
  exact ⟨[],by decide,emptyArranged size⟩
private theorem classifyc2_0 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 2) (size : s.card=0) : Classified G s c2_0 := by
  exact ⟨[],by decide,emptyArranged size⟩
private theorem classifyc2_1 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 2) (size : s.card=1) : Classified G s c2_1 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 1 := nonneighborsSmall hv sm
  have hb := boundedSize tri 0 _ hsmall
  change (H G s v).card ≤ 0 at hb
  have choices : (N G s v).card=0 := by omega
  rcases choices with hd
  · obtain ⟨g,mem,has⟩ := classifyc1_0 tri hsmall (by omega : (H G s v).card=0)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=0) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c1_0,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc2_1_code0 lay (lists code0 2 tcode0 ocode0 simcode0 valcode0 optcode0 _ devc2_1_code0 row good)
private theorem classifyc2_2 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 2) (size : s.card=2) : Classified G s c2_2 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 1 := nonneighborsSmall hv sm
  have hb := boundedSize tri 0 _ hsmall
  change (H G s v).card ≤ 0 at hb
  have choices : (N G s v).card=1 := by omega
  rcases choices with hd
  · obtain ⟨g,mem,has⟩ := classifyc1_0 tri hsmall (by omega : (H G s v).card=0)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=1) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c1_0,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc2_2_code0 lay (lists code0 2 tcode0 ocode0 simcode0 valcode0 optcode0 _ devc2_2_code0 row good)
private theorem classifyc3_3 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 3) (size : s.card=3) : Classified G s c3_3 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 2 := nonneighborsSmall hv sm
  have hb := boundedSize tri 1 _ hsmall
  change (H G s v).card ≤ 2 at hb
  have choices : (N G s v).card=0 ∨ (N G s v).card=1 ∨ (N G s v).card=2 := by omega
  rcases choices with hd|hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc2_2 tri hsmall (by omega : (H G s v).card=2)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=0) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_3_code2 lay (lists code2 3 tcode2 ocode2 simcode2 valcode2 optcode2 _ devc3_3_code2 row good)
  · obtain ⟨g,mem,has⟩ := classifyc2_1 tri hsmall (by omega : (H G s v).card=1)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=1) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_1,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_3_code1 lay (lists code1 3 tcode1 ocode1 simcode1 valcode1 optcode1 _ devc3_3_code1 row good)
  · obtain ⟨g,mem,has⟩ := classifyc2_0 tri hsmall (by omega : (H G s v).card=0)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=2) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_0,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_3_code0 lay (lists code0 3 tcode0 ocode0 simcode0 valcode0 optcode0 _ devc3_3_code0 row good)
private theorem classifyc3_4 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 3) (size : s.card=4) : Classified G s c3_4 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 2 := nonneighborsSmall hv sm
  have hb := boundedSize tri 1 _ hsmall
  change (H G s v).card ≤ 2 at hb
  have choices : (N G s v).card=1 ∨ (N G s v).card=2 := by omega
  rcases choices with hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc2_2 tri hsmall (by omega : (H G s v).card=2)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=1) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_4_code2 lay (lists code2 3 tcode2 ocode2 simcode2 valcode2 optcode2 _ devc3_4_code2 row good)
  · obtain ⟨g,mem,has⟩ := classifyc2_1 tri hsmall (by omega : (H G s v).card=1)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=2) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_1,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_4_code1 lay (lists code1 3 tcode1 ocode1 simcode1 valcode1 optcode1 _ devc3_4_code1 row good)
private theorem classifyc3_5 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 3) (size : s.card=5) : Classified G s c3_5 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 2 := nonneighborsSmall hv sm
  have hb := boundedSize tri 1 _ hsmall
  change (H G s v).card ≤ 2 at hb
  have choices : (N G s v).card=2 := by omega
  rcases choices with hd
  · obtain ⟨g,mem,has⟩ := classifyc2_2 tri hsmall (by omega : (H G s v).card=2)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=2) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c2_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc3_5_code2 lay (lists code2 3 tcode2 ocode2 simcode2 valcode2 optcode2 _ devc3_5_code2 row good)
private theorem classifyc4_7 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 4) (size : s.card=7) : Classified G s c4_7 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 3 := nonneighborsSmall hv sm
  have hb := boundedSize tri 2 _ hsmall
  change (H G s v).card ≤ 5 at hb
  have choices : (N G s v).card=1 ∨ (N G s v).card=2 ∨ (N G s v).card=3 := by omega
  rcases choices with hd|hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc3_5 tri hsmall (by omega : (H G s v).card=5)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=1) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc4_7_code8 lay (lists code8 4 tcode8 ocode8 simcode8 valcode8 optcode8 _ devc4_7_code8 row good)
  · obtain ⟨g,mem,has⟩ := classifyc3_4 tri hsmall (by omega : (H G s v).card=4)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=2) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact certify checkc4_7_code5 lay (lists code5 4 tcode5 ocode5 simcode5 valcode5 optcode5 _ devc4_7_code5 row good)
    · exact certify checkc4_7_code6 lay (lists code6 4 tcode6 ocode6 simcode6 valcode6 optcode6 _ devc4_7_code6 row good)
    · exact certify checkc4_7_code7 lay (lists code7 4 tcode7 ocode7 simcode7 valcode7 optcode7 _ devc4_7_code7 row good)
  · obtain ⟨g,mem,has⟩ := classifyc3_3 tri hsmall (by omega : (H G s v).card=3)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=3) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact certify checkc4_7_code3 lay (lists code3 4 tcode3 ocode3 simcode3 valcode3 optcode3 _ devc4_7_code3 row good)
    · exact certify checkc4_7_code4 lay (lists code4 4 tcode4 ocode4 simcode4 valcode4 optcode4 _ devc4_7_code4 row good)
private theorem classifyc4_8 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 4) (size : s.card=8) : Classified G s c4_8 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 3 := nonneighborsSmall hv sm
  have hb := boundedSize tri 2 _ hsmall
  change (H G s v).card ≤ 5 at hb
  have choices : (N G s v).card=2 ∨ (N G s v).card=3 := by omega
  rcases choices with hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc3_5 tri hsmall (by omega : (H G s v).card=5)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=2) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc4_8_code8 lay (lists code8 4 tcode8 ocode8 simcode8 valcode8 optcode8 _ devc4_8_code8 row good)
  · obtain ⟨g,mem,has⟩ := classifyc3_4 tri hsmall (by omega : (H G s v).card=4)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=3) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact certify checkc4_8_code5 lay (lists code5 4 tcode5 ocode5 simcode5 valcode5 optcode5 _ devc4_8_code5 row good)
    · exact certify checkc4_8_code6 lay (lists code6 4 tcode6 ocode6 simcode6 valcode6 optcode6 _ devc4_8_code6 row good)
    · exact certify checkc4_8_code7 lay (lists code7 4 tcode7 ocode7 simcode7 valcode7 optcode7 _ devc4_8_code7 row good)
private theorem classifyc4_9 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 4) (size : s.card=9) : Classified G s c4_9 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 3 := nonneighborsSmall hv sm
  have hb := boundedSize tri 2 _ hsmall
  change (H G s v).card ≤ 5 at hb
  have choices : (N G s v).card=3 := by omega
  rcases choices with hd
  · obtain ⟨g,mem,has⟩ := classifyc3_5 tri hsmall (by omega : (H G s v).card=5)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=3) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c3_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact certify checkc4_9_code8 lay (lists code8 4 tcode8 ocode8 simcode8 valcode8 optcode8 _ devc4_9_code8 row good)
private theorem classifyc5_12 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 5) (size : s.card=12) : Classified G s c5_12 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 4 := nonneighborsSmall hv sm
  have hb := boundedSize tri 3 _ hsmall
  change (H G s v).card ≤ 9 at hb
  have choices : (N G s v).card=2 ∨ (N G s v).card=3 ∨ (N G s v).card=4 := by omega
  rcases choices with hd|hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc4_9 tri hsmall (by omega : (H G s v).card=9)
    simp [c4_9] at mem
  · obtain ⟨g,mem,has⟩ := classifyc4_8 tri hsmall (by omega : (H G s v).card=8)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=3) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c4_8,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact certify checkc5_12_code19 lay (lists code19 5 tcode19 ocode19 simcode19 valcode19 optcode19 _ devc5_12_code19 row good)
    · exact certify checkc5_12_code20 lay (lists code20 5 tcode20 ocode20 simcode20 valcode20 optcode20 _ devc5_12_code20 row good)
    · exact certify checkc5_12_code18 lay (lists code18 5 tcode18 ocode18 simcode18 valcode18 optcode18 _ devc5_12_code18 row good)
  · obtain ⟨g,mem,has⟩ := classifyc4_7 tri hsmall (by omega : (H G s v).card=7)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=4) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c4_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact certify checkc5_12_code16 lay (lists code16 5 tcode16 ocode16 simcode16 valcode16 optcode16 _ devc5_12_code16 row good)
    · exact certify checkc5_12_code11 lay (lists code11 5 tcode11 ocode11 simcode11 valcode11 optcode11 _ devc5_12_code11 row good)
    · exact certify checkc5_12_code10 lay (lists code10 5 tcode10 ocode10 simcode10 valcode10 optcode10 _ devc5_12_code10 row good)
    · exact certify checkc5_12_code14 lay (lists code14 5 tcode14 ocode14 simcode14 valcode14 optcode14 _ devc5_12_code14 row good)
    · exact certify checkc5_12_code15 lay (lists code15 5 tcode15 ocode15 simcode15 valcode15 optcode15 _ devc5_12_code15 row good)
    · exact certify checkc5_12_code12 lay (lists code12 5 tcode12 ocode12 simcode12 valcode12 optcode12 _ devc5_12_code12 row good)
    · exact certify checkc5_12_code17 lay (lists code17 5 tcode17 ocode17 simcode17 valcode17 optcode17 _ devc5_12_code17 row good)
    · exact certify checkc5_12_code13 lay (lists code13 5 tcode13 ocode13 simcode13 valcode13 optcode13 _ devc5_12_code13 row good)
    · exact certify checkc5_12_code9 lay (lists code9 5 tcode9 ocode9 simcode9 valcode9 optcode9 _ devc5_12_code9 row good)
private theorem classifyc5_13 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 5) (size : s.card=13) : Classified G s c5_13 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 4 := nonneighborsSmall hv sm
  have hb := boundedSize tri 3 _ hsmall
  change (H G s v).card ≤ 9 at hb
  have choices : (N G s v).card=3 ∨ (N G s v).card=4 := by omega
  rcases choices with hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc4_9 tri hsmall (by omega : (H G s v).card=9)
    simp [c4_9] at mem
  · obtain ⟨g,mem,has⟩ := classifyc4_8 tri hsmall (by omega : (H G s v).card=8)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=4) sm tri (by omega) has
    have lay := layout hv tri eh en row graph edges
    simp only [c4_8,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact certify checkc5_13_code19 lay (lists code19 5 tcode19 ocode19 simcode19 valcode19 optcode19 _ devc5_13_code19 row good)
    · exact certify checkc5_13_code20 lay (lists code20 5 tcode20 ocode20 simcode20 valcode20 optcode20 _ devc5_13_code20 row good)
    · exact certify checkc5_13_code18 lay (lists code18 5 tcode18 ocode18 simcode18 valcode18 optcode18 _ devc5_13_code18 row good)
private theorem classifyc5_14 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 5) (size : s.card=14) : Classified G s c5_14 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 4 := nonneighborsSmall hv sm
  have hb := boundedSize tri 3 _ hsmall
  change (H G s v).card ≤ 9 at hb
  have choices : (N G s v).card=4 := by omega
  rcases choices with hd
  · obtain ⟨g,mem,has⟩ := classifyc4_9 tri hsmall (by omega : (H G s v).card=9)
    simp [c4_9] at mem
private theorem classifyc6_18 {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (tri : G.CliqueFree 3) (sm : Small G s 6) (size : s.card=18) : Classified G s c6_18 := by
  obtain ⟨v,hv,minim⟩ := Finset.exists_min_image s (fun x => (N G s x).card) (Finset.card_pos.mp (by omega : 0 < s.card))
  have degree := sm (N G s v) (Finset.filter_subset ..) (neighborsIndependent tri s v)
  have sizes' := sizes (G:=G) hv
  have hsmall : Small G (H G s v) 5 := nonneighborsSmall hv sm
  have hb := boundedSize tri 4 _ hsmall
  change (H G s v).card ≤ 14 at hb
  have choices : (N G s v).card=3 ∨ (N G s v).card=4 ∨ (N G s v).card=5 := by omega
  rcases choices with hd|hd|hd
  · obtain ⟨g,mem,has⟩ := classifyc5_14 tri hsmall (by omega : (H G s v).card=14)
    simp [c5_14] at mem
  · obtain ⟨g,mem,has⟩ := classifyc5_13 tri hsmall (by omega : (H G s v).card=13)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=4) sm tri (by omega) has
    have lb (j : Fin _) := (minim (en j) (Finset.mem_filter.mp (en j).property).1).trans (rowDegree tri eh en row edges j)
    rw [hd] at lb
    simp only [c5_13,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · exact False.elim (excludeMin code33 6 tcode33 ocode33 simcode33 valcode33 optcode33 fcode33 _ eqcode33 endc6_18_code33 row good lb)
  · obtain ⟨g,mem,has⟩ := classifyc5_12 tri hsmall (by omega : (H G s v).card=12)
    obtain ⟨eh,en,row,good,graph,edges⟩ := attachment (d:=5) sm tri (by omega) has
    have lb (j : Fin _) := (minim (en j) (Finset.mem_filter.mp (en j).property).1).trans (rowDegree tri eh en row edges j)
    rw [hd] at lb
    simp only [c5_12,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (excludeMin code30 6 tcode30 ocode30 simcode30 valcode30 optcode30 fcode30 _ eqcode30 endc6_18_code30 row good lb)
    · exact False.elim (excludeMin code31 6 tcode31 ocode31 simcode31 valcode31 optcode31 fcode31 _ eqcode31 endc6_18_code31 row good lb)
    · exact False.elim (excludeMin code32 6 tcode32 ocode32 simcode32 valcode32 optcode32 fcode32 _ eqcode32 endc6_18_code32 row good lb)
    · exact False.elim (excludeMin code24 6 tcode24 ocode24 simcode24 valcode24 optcode24 fcode24 _ eqcode24 endc6_18_code24 row good lb)
    · exact False.elim (excludeMin code28 6 tcode28 ocode28 simcode28 valcode28 optcode28 fcode28 _ eqcode28 endc6_18_code28 row good lb)
    · exact False.elim (excludeMin code23 6 tcode23 ocode23 simcode23 valcode23 optcode23 fcode23 _ eqcode23 endc6_18_code23 row good lb)
    · exact False.elim (excludeMin code29 6 tcode29 ocode29 simcode29 valcode29 optcode29 fcode29 _ eqcode29 endc6_18_code29 row good lb)
    · exact False.elim (excludeMin code27 6 tcode27 ocode27 simcode27 valcode27 optcode27 fcode27 _ eqcode27 endc6_18_code27 row good lb)
    · exact False.elim (excludeMin code26 6 tcode26 ocode26 simcode26 valcode26 optcode26 fcode26 _ eqcode26 endc6_18_code26 row good lb)
    · exact False.elim (excludeMin code25 6 tcode25 ocode25 simcode25 valcode25 optcode25 fcode25 _ eqcode25 endc6_18_code25 row good lb)
    · exact False.elim (excludeMin code21 6 tcode21 ocode21 simcode21 valcode21 optcode21 fcode21 _ eqcode21 endc6_18_code21 row good lb)
    · exact False.elim (excludeMin code22 6 tcode22 ocode22 simcode22 valcode22 optcode22 fcode22 _ eqcode22 endc6_18_code22 row good lb)

end RamseyNumbers
theorem Bounds.ramsey_3_6 : Bounds.ramsey_3_6.Statement := by
  classical
  intro G
  by_contra! both
  obtain ⟨tri,six⟩ := both
  have sm : RamseyFrame.Small G Finset.univ 6 := by
    intro t _ ind
    by_contra! big
    obtain ⟨u,sub,card⟩ := Finset.exists_subset_card_eq big
    have ok : Gᶜ.IsClique (u : Set (Fin 18)) := by
      intro x hx y hy ne
      exact ⟨ne,ind (sub hx) (sub hy) ne⟩
    exact six u ⟨ok,card⟩
  obtain ⟨_,mem,_⟩ := RamseyNumbers.classifyc6_18 tri sm (by simp)
  simp [RamseyNumbers.c6_18] at mem
