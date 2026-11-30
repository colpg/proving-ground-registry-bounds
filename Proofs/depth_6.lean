import Bounds.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
-- Uses the lower-bound certificate from colpg/proving-ground-sorting-networks, Apache-2.0.
-- https://github.com/colpg/proving-ground-sorting-networks/blob/98cd4e08e5b57248d2a7d92a07055fddc680c6ea/Proofs/low_5.lean
-- Model translations from colpg/proving-ground-sorting-bridge, Apache-2.0.
set_option Elab.async false
set_option maxHeartbeats 0


namespace Sorting


abbrev Comparator := Nat × Nat


abbrev Network := List Comparator


def step (c : Comparator) (v : List Nat) : List Nat :=
  if c.1 < v.length ∧ c.2 < v.length then
    (v.set c.1 (min (v.getD c.1 0) (v.getD c.2 0))).set c.2 (max (v.getD c.1 0) (v.getD c.2 0))
  else v


def run (net : Network) (v : List Nat) : List Nat := net.foldl (fun v c => step c v) v


def Sorts (n : Nat) (net : Network) : Prop :=
  ∀ v : List Nat, v.length = n → (run net v).Pairwise (· ≤ ·)


def HasSorter (n s : Nat) : Prop :=
  ∃ net : Network, net.length ≤ s ∧ (∀ c ∈ net, c.1 < c.2 ∧ c.2 < n) ∧ Sorts n net



end Sorting
abbrev Sorting.low_5.Statement := ¬ Sorting.HasSorter 5 8

open Sorting

private structure SGFiveGate where
  c : Comparator
  fixed : Nat
  moved : Nat
  delta : Nat

private def gates5 : List SGFiveGate := [⟨(0,1),3722304989,572662306,1⟩,⟨(0,2),4126537205,168430090,3⟩,⟨(1,2),4092851187,202116108,2⟩,⟨(0,3),4283826005,11141290,7⟩,⟨(1,3),4281597747,13369548,6⟩,⟨(2,3),4279238415,15728880,4⟩,⟨(0,4),4294923605,43690,15⟩,⟨(1,4),4294914867,52428,14⟩,⟨(2,4),4294905615,61680,12⟩,⟨(3,4),4294902015,65280,8⟩]
private def row5 (i : Nat) := (List.range 5).map fun j => (i.testBit j).toNat
private def image5 (g : SGFiveGate) (m : Nat) := (m &&& g.fixed) ||| ((m &&& g.moved) <<< g.delta)
private def sortsMask5 (cs : Network) (m : Nat) :=
  ∀ i < 32, m.testBit i = true → (run cs (row5 i)).Pairwise (· ≤ ·)

private theorem gate5 {c : Comparator} (h : c.1 < c.2 ∧ c.2 < 5) :
    ∃ g ∈ gates5, g.c = c := by
  have table : (List.range 5).all (fun i => (List.range 5).all fun j =>
      decide (j ≤ i) || gates5.any (fun g => g.c == (i,j))) = true := by decide +kernel
  have a := List.all_eq_true.mp table c.1 (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a c.2 (List.mem_range.mpr h.2)
  simpa [show ¬c.2 ≤ c.1 by omega] using b

private theorem tail5 {m q : Nat} {g : SGFiveGate} {cs : Network}
    (hg : g ∈ gates5) (sub : q &&& image5 g m = q) (ok : sortsMask5 (g.c :: cs) m) :
    sortsMask5 cs q := by
  have table : gates5.all (fun d => (List.range 32).all fun i => decide
      ((d.fixed.testBit i = true → step d.c (row5 i) = row5 i) ∧
       (d.delta ≤ i → d.moved.testBit (i-d.delta) = true →
          step d.c (row5 (i-d.delta)) = row5 i))) = true := by decide +kernel
  intro i hi hq
  have law := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table g hg) i (List.mem_range.mpr hi))
  have b := congrArg (fun z : Nat => z.testBit i) sub
  simp only [Nat.testBit_and,hq,Bool.true_and] at b
  simp only [image5,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq] at b
  rcases b with ⟨old,fixed⟩ | ⟨hh,old,moved⟩
  · rw [← law.1 fixed]
    exact ok i hi old
  · rw [← law.2 hh moved]
    exact ok (i-g.delta) (by omega) old

private def bad5 (layer : List Nat) := layer.all fun m => (List.range 32).any fun i =>
  m.testBit i && !decide ((row5 i).Pairwise (· ≤ ·))
private def hop5 (layer next : List Nat) := layer.all fun m => gates5.all fun g =>
  next.any fun q => q &&& image5 g m == q
private def check5 (layer : List Nat) : List (List Nat) → Bool
  | [] => bad5 layer
  | next :: rest => bad5 layer && (hop5 layer next && check5 next rest)

private theorem impossible5 (layer : List Nat) (rest : List (List Nat)) (h : check5 layer rest = true)
    {m : Nat} (hm : m ∈ layer) (cs : Network) (hl : cs.length ≤ rest.length)
    (hg : ∀ c ∈ cs, c.1 < c.2 ∧ c.2 < 5) : ¬ sortsMask5 cs m := by
  intro ok
  have bad : bad5 layer = true := by
    cases rest with
    | nil => exact h
    | cons d ds => exact (Bool.and_eq_true_iff.mp h).1
  induction rest generalizing layer cs m with
  | nil =>
    have e : cs = [] := by simpa using hl
    subst cs
    obtain ⟨i,hi,wi⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad m hm)
    have hi' := List.mem_range.mp hi
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp wi
    exact (by simpa using no : ¬ (row5 i).Pairwise (· ≤ ·)) (ok i hi' yes)
  | cons next rest ih =>
    obtain ⟨hop,chk⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    cases cs with
    | nil =>
      obtain ⟨i,hi,wi⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad m hm)
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp wi
      exact (by simpa using no : ¬ (row5 i).Pairwise (· ≤ ·)) (ok i (List.mem_range.mp hi) yes)
    | cons c cs =>
      obtain ⟨g,mem,rfl⟩ := gate5 (hg c (List.mem_cons_self ..))
      obtain ⟨q,hq,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hop m hm) g mem)
      have tail := tail5 mem (eq_of_beq hs) ok
      have bad' : bad5 next = true := by
        cases rest with
        | nil => exact chk
        | cons b bs => exact (Bool.and_eq_true_iff.mp chk).1
      exact ih next chk hq cs (by simpa using hl) (fun d hd => hg d (List.mem_cons_of_mem _ hd)) tail bad'

private def frontier5 : List (List Nat) := [
  [3722304989,4092851187,4126537205,4279238415,4281597747,4283826005,4294902015,4294905615,4294914867,4294923605],
  [3708673293,3722248413,3722251533,4082234193,4092788979,4092809553,4113691953,4126474485,4126486833,4279186179,4279194885,4281536259,4281554193,4283764485,4283773713,3587560917,3713391957,3722270037,4059165169,4080268083,4092801843,4116051285,4126496085,4278451971,4278583045,4279176975,4279369489,4281545523,4283782485,4294901775,4294901811,4294901845,4294902531,4294903045,4294906129],
  [3587506389,3708620045,3708638469,3713338629,3722248205,4059103473,4080226577,4082184977,4082192721,4092788817,4113641777,4113650961,4116001041,4126474289,4278408449,4278530817,4279177473,4279308033,4281533697,4283761409,3520188881,3578123589,3578910033,3587523909,3587526993,3708148997,3708935441,3713352789,3713357073,3722248277,3722249477,3722252561,3724476433,3741441793,3755933953,4046582065,4048679249,4059115825,4059124049,4077122307,4078039825,4080218163,4080218883,4092788787,4092789507,4092793105,4093575171,4110808325,4111594769,4116009045,4116010245,4126474325,4126475525,4126478609,4127129605,4144101121,4160160001,4278390531,4278399747,4278521605,4278539525,4279173135,4279173891,4279174405,4279317265,4279325969,4281532467,4281533187,4281536785,4282318851,4283760725,4283761925,4283765009,4284416005,4285988881],
  [3520135377,3573667073,3587506433,3708616717,3708621057,3708882177,3713335313,4077080833,4080205827,4082171985,4082172673,4110758145,4113629233,4113630465,4115988485,3587506245,3587506257,3588030469,3589603345,3708095749,3708110085,3708114177,3708617989,3712288005,3713336325,3713336577,3713859589,3741388545,3741406465,3742302465,3746889985,4046532657,4046532881,4046541073,4048630033,4048638033,4048638225,4059103281,4059103313,4059234321,4059365393,4077990161,4077990657,4077998353,4080209937,4080210177,4082176273,4084400145,4111544593,4111552785,4111553793,4113633553,4115730705,4115992593,4115992833,4118085649,4144050945,4144059649,4147314945,4149543169,4278257409,4278260481,4278387969,4278391041,4278518529,4278522113,4278649089,4279304961,4279305473,4279435521,4279566593,3511800145,3520155985,3578086725,3578090757,3578876241,3578877201,3579134037,3579135237,3579138321,3708900625,3722379265,4044484881,4059107601,4060020737,4076991233,4077073155,4092788993,4093050881,4110767365,4126605313,4278387459,4278519045,4279173123,4279173125,4279308561,4280221697,4281532433,4281794561,4283891713],
  [3506557185,3520135425,3707831553,3708092673,3708878865,4046520337,4048617489,4077060099,4077977857,4110487809,4110745605,4111532289,3511763025,3520135249,3520397329,3520921601,3522232337,3573634305,3573895425,3574678785,3578069061,3578073345,3578855505,3578856705,3579117573,3579117585,3579117825,3587506177,3708093445,3708616709,3708747777,3709665281,3712286725,3713335297,3741385473,3741389057,3741516033,3742433537,4044435473,4044435713,4044443665,4044443905,4046524673,4048621825,4076933889,4076941569,4076949761,4077064449,4077981713,4080205825,4082302977,4082434049,4111536145,4113760257,4113891329,4115988481,4144038657,4144039169,4144169217,4144300289,3511767313,3573892357,3574681873,3578070277,3578859793,4059234305,4059365377,4278648833,4279435265,4279566337],
  [3506524417,3511746577,3511746817,3520135169,3573613825,3573616897,3573874693,3573874945,3574661137,3574661377,3707830529,3708092417,3708878849,4043378945,4044423185,4044423425,4046520321,4048617473,4076929281,4077060097,4077977601,4110483713,4110745601,4111532033,3507572753,3579117569,3741515777],
  [3506508033,3507552273,3507552513,3511746561,3573612801,3573874689,3574661121,3707830273,4043374849,4044423169,4076929025,4110483457],
  [3506503937,3507552257,3573612545,4043374593]]

theorem Sorting.low_5 : Sorting.low_5.Statement := by
  intro ⟨cs,hl,hg,sorts⟩
  have cert : check5 [4294967295] frontier5 = true := by decide +kernel
  apply impossible5 [4294967295] frontier5 cert (List.mem_cons_self ..) cs hl hg
  intro i _ _
  exact sorts (row5 i) (by simp [row5])



open LeapsInBounds


abbrev Bridge.normal_form.Statement : Prop :=
  ∀ (v : Nat → Nat) (c : Nat × Nat),
    SortingNetwork.applyComparator v (min c.1 c.2, max c.1 c.2) = SortingNetwork.applyComparator v c


abbrev Bridge.length_step.Statement : Prop :=
  ∀ (c : Nat × Nat) (l : List Nat), (Sorting.step c l).length = l.length


abbrev Bridge.length_run.Statement : Prop :=
  ∀ (net : List (Nat × Nat)) (l : List Nat), (Sorting.run net l).length = l.length


abbrev Bridge.step_agrees.Statement : Prop :=
  ∀ (c : Nat × Nat) (l : List Nat), c.1 < c.2 → c.2 < l.length →
    ∀ k, (Sorting.step c l).getD k 0 = SortingNetwork.applyComparator (fun k => l.getD k 0) c k


abbrev Bridge.run_agrees.Statement : Prop :=
  ∀ (net : List (Nat × Nat)) (l : List Nat), (∀ c ∈ net, c.1 < c.2 ∧ c.2 < l.length) →
    ∀ k, (Sorting.run net l).getD k 0 = SortingNetwork.run net (fun k => l.getD k 0) k


abbrev Bridge.run_local.Statement : Prop :=
  ∀ (n : Nat) (net : List (Nat × Nat)) (v w : Nat → Nat),
    (∀ c ∈ net, c.1 < n ∧ c.2 < n) → (∀ k, k < n → v k = w k) →
    ∀ k, k < n → SortingNetwork.run net v k = SortingNetwork.run net w k


abbrev Bridge.run_normal.Statement : Prop :=
  ∀ (net : List (Nat × Nat)) (v : Nat → Nat),
    SortingNetwork.run (net.map fun c => (min c.1 c.2, max c.1 c.2)) v = SortingNetwork.run net v


abbrev Bridge.to_theirs.Statement : Prop :=
  ∀ n s : Nat, Sorting.HasSorter n s → SortingNetwork.SizeUpperBound n s


abbrev Bridge.to_ours.Statement : Prop :=
  ∀ n s : Nat, SortingNetwork.SizeUpperBound n s → Sorting.HasSorter n s



theorem Bridge.length_step : Bridge.length_step.Statement := by
  intro c l
  unfold Sorting.step
  split <;> simp

theorem Bridge.length_run : Bridge.length_run.Statement := by
  intro net
  induction net with
  | nil => intro l; rfl
  | cons c cs ih =>
    intro l
    exact (ih (Sorting.step c l)).trans (Bridge.length_step c l)

open LeapsInBounds

theorem Bridge.step_agrees : Bridge.step_agrees.Statement := by
  intro c l hlt bound k
  have fstBound := Nat.lt_trans hlt bound
  simp only [Sorting.step, SortingNetwork.applyComparator, Nat.min_eq_left hlt.le,
    Nat.max_eq_right hlt.le, fstBound, bound, and_self, ite_true, List.getD_eq_getElem?_getD,
    List.getElem?_set, List.length_set]
  rcases eq_or_ne k c.1 with rfl | hk
  · simp [hlt.ne', fstBound]
  · rcases eq_or_ne k c.2 with rfl | hk'
    · simp [bound, hk]
    · simp [hk, hk', Ne.symm hk, Ne.symm hk']

open LeapsInBounds

theorem Bridge.run_agrees : Bridge.run_agrees.Statement := by
  intro net
  induction net with
  | nil => intro l _ k; rfl
  | cons c cs ih =>
    intro l valid k
    obtain ⟨ordered, bounded⟩ := valid c (by simp)
    have tailOk : ∀ d ∈ cs, d.1 < d.2 ∧ d.2 < (Sorting.step c l).length := by
      rw [Bridge.length_step]
      intro d hd
      exact valid d (List.mem_cons_of_mem c hd)
    have agree := funext (Bridge.step_agrees c l ordered bounded)
    simpa only [Sorting.run, SortingNetwork.run, List.foldl_cons, agree] using ih (Sorting.step c l) tailOk k

theorem Bridge.normal_form : Bridge.normal_form.Statement := by
  intro v c
  obtain ⟨i, j⟩ := c
  have h : min i j ≤ max i j := (Nat.min_le_left i j).trans (Nat.le_max_left i j)
  simp [LeapsInBounds.SortingNetwork.applyComparator, Nat.min_eq_left h, Nat.max_eq_right h]

open LeapsInBounds.SortingNetwork

theorem Bridge.run_normal : Bridge.run_normal.Statement := by
  intro net
  induction net with
  | nil => intro v; rfl
  | cons c cs ih =>
    intro v
    simp only [List.map_cons, SortingNetwork.run, List.foldl_cons, Bridge.normal_form]
    exact ih (applyComparator v c)
open LeapsInBounds

private def orient (p : Nat × Nat) := (min p.1 p.2, max p.1 p.2)

private theorem oriented {n cs} (h : SortingNetwork.IsNetwork n cs) :
    ∀ p ∈ cs.map orient, p.1 < p.2 ∧ p.2 < n := by
  intro p hp
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hb,hn⟩ := h _ hab
  simp only [orient, Prod.mk.injEq] at *
  constructor <;> omega

theorem Bridge.to_ours : Bridge.to_ours.Statement := by
  rintro n s ⟨cs,hw,hs,hsize⟩
  refine ⟨cs.map orient, by simpa using hsize, oriented hw, ?_⟩
  intro x hx
  have agree := Bridge.run_agrees (cs.map orient) x (hx ▸ oriented hw)
  have same := Bridge.run_normal cs (fun i => x.getD i 0)
  have compare (i j : Nat) (hij : i < j) (hj : j < n) :
      (Sorting.run (cs.map orient) x).getD i 0 ≤ (Sorting.run (cs.map orient) x).getD j 0 := by
    rw [agree, agree, show SortingNetwork.run (cs.map orient) (fun k => x.getD k 0) = _ from same]
    exact hs _ i j hij.le hj
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := compare i j hij (by simpa [Bridge.length_run, hx] using hj)
  simpa [List.getD_eq_getElem?_getD, hi, hj] using h
set_option maxHeartbeats 0
namespace LayerCapacity
open LeapsInBounds.SortingNetwork
private abbrev Wire := Nat → Nat
private abbrev Comp := Nat × Nat
private def tick (t : Wire) (c : Comp) (j : Nat) :=
  if j=c.1 ∨ j=c.2 then max (t c.1) (t c.2)+1 else t j
private theorem monotoneTick (t : Wire) (c : Comp) (j : Nat) : t j ≤ tick t c j := by
  unfold tick
  split
  · rename_i h
    rcases h with rfl | rfl <;> omega
  · rfl
private theorem finalLe (cs : List Comp) (t : Wire) (j : Nat) : t j ≤ cs.foldl tick t j := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih => exact (monotoneTick t c j).trans (ih (tick t c))
private def avail (n : Nat) (t : Wire) (k : Nat) := (Finset.range n).filter (fun j => t j ≤ k)
private def space (n d : Nat) (t : Wire) := ∑ k ∈ Finset.range d, (avail n t k).card / 2
private theorem less (n d : Nat) (t : Wire) (c : Comp) (ha : c.1 < n) (hb : c.2 < n)
    (ne : c.1 ≠ c.2) (hl : max (t c.1) (t c.2) < d) :
    space n d (tick t c) < space n d t := by
  have sub (k) : avail n (tick t c) k ⊆ avail n t k := by
    intro j hj
    apply Finset.mem_filter.mpr
    obtain ⟨h,le⟩ := Finset.mem_filter.mp hj
    exact ⟨h,(monotoneTick t c j).trans le⟩
  apply Finset.sum_lt_sum (fun k _ => Nat.div_le_div_right (Finset.card_le_card (sub k)))
  let k := max (t c.1) (t c.2)
  refine ⟨k,Finset.mem_range.mpr hl,?_⟩
  let A := avail n t k
  let B := avail n (tick t c) k
  have ax : c.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,le_max_left ..⟩
  have ay : c.2 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,le_max_right ..⟩
  have bx : c.1 ∉ B := by simp [B,avail,tick,k]
  have by' : c.2 ∉ B := by simp [B,avail,tick,k]
  have inc : insert c.1 (insert c.2 B) ⊆ A :=
    Finset.insert_subset ax (Finset.insert_subset ay (sub k))
  have h := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem (by simpa [ne] using bx),Finset.card_insert_of_notMem by'] at h
  change B.card/2 < A.card/2
  omega
private theorem pack (n d : Nat) (t : Wire) (cs : List Comp) (hn : IsNetwork n cs)
    (hb : ∀ j < n, cs.foldl tick t j ≤ d) : cs.length ≤ space n d t := by
  induction cs generalizing t with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a,b,ne⟩ := hn c (by simp)
    have next := finalLe cs (tick t c) c.1
    have endAt := hb c.1 a
    change cs.foldl tick (tick t c) c.1 ≤ d at endAt
    have step := next.trans endAt
    simp [tick] at step
    have dec := less n d t c a b ne (by omega)
    have tail := ih (tick t c) (fun v hv => hn v (by simp [hv])) hb
    simp only [List.length_cons]
    omega
private theorem maxBound (xs : List Nat) (i : Nat) (h : i ∈ xs) : i ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem sizeOfDepth (n d : Nat) (cs : List Comp) (hn : IsNetwork n cs) (hd : depth n cs ≤ d) :
    cs.length ≤ d * (n/2) := by
  have upper := pack n d (fun _ => 0) cs hn (by
    intro j hj
    apply le_trans _ hd
    exact maxBound _ (steps cs j) (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  simpa [space,avail,Nat.nsmul_eq_mul] using upper
end LayerCapacity
private theorem oddWireDepth : Bounds.depth_5.Statement := by
  intro cs hn hs
  by_contra! small
  have layers : LeapsInBounds.SortingNetwork.depth 5 cs ≤ 4 := by omega
  have count := LayerCapacity.sizeOfDepth 5 4 cs hn layers
  exact Sorting.low_5 (Bridge.to_ours 5 8 ⟨cs,hn,hs,count⟩)
open LeapsInBounds.SortingNetwork
namespace RemoveLastWire
private abbrev Comp := Nat × Nat
private abbrev Wire := Nat → Nat
private def keep (n : Nat) (c : Comp) : Bool := decide (c.1 < n ∧ c.2 < n)
private def agrees (n M : Nat) (u v : Wire) : Prop :=
  (∀ i < n, u i = v i) ∧ u n = M ∧ ∀ i < n, v i ≤ M

private theorem keepStep (n M : Nat) (u v : Wire) (c : Comp)
    (h : agrees n M u v) (hc : c.1 < n ∧ c.2 < n) :
    agrees n M (applyComparator u c) (applyComparator v c) := by
  have lo : min c.1 c.2 < n := by omega
  have hi : max c.1 c.2 < n := by omega
  refine ⟨?_,?_,?_⟩
  · intro i iN
    simp only [applyComparator,h.1 _ lo,h.1 _ hi,h.1 i iN]
  · simpa [applyComparator,Ne.symm lo.ne,Ne.symm hi.ne] using h.2.1
  · intro i iN
    have a := h.2.2 _ lo
    have b := h.2.2 _ hi
    unfold applyComparator
    split <;> first | omega | split <;> first | omega | exact h.2.2 i iN

private theorem dropStep (n M : Nat) (u v : Wire) (c : Comp)
    (h : agrees n M u v) (hc : c.1 < n+1 ∧ c.2 < n+1 ∧ c.1 ≠ c.2)
    (drop : ¬(c.1 < n ∧ c.2 < n)) : applyComparator u c=u := by
  have lo : min c.1 c.2 < n := by omega
  have hi : max c.1 c.2 = n := by omega
  have le : u (min c.1 c.2) ≤ u n := by rw [h.1 _ lo,h.2.1]; exact h.2.2 _ lo
  funext j
  simp only [applyComparator,hi,min_eq_left le,max_eq_right le]
  split
  · rename_i e; rw [e]
  · split
    · rename_i e; rw [e]
    · rfl

private theorem simulation (n M : Nat) (cs : List Comp) (net : IsNetwork (n+1) cs)
    (u v : Wire) (h : agrees n M u v) : agrees n M (run cs u) (run (cs.filter (keep n)) v) := by
  induction cs generalizing u v with
  | nil => exact h
  | cons c cs ih =>
    have tail : IsNetwork (n+1) cs := fun x hx => net x (by simp [hx])
    by_cases hc : c.1 < n ∧ c.2 < n
    · simp only [List.filter_cons,keep,decide_eq_true hc,ite_true]
      exact ih tail _ _ (keepStep n M u v c h hc)
    · simp only [List.filter_cons,keep,decide_eq_false hc,Bool.false_eq_true,ite_false]
      change agrees n M (run cs (applyComparator u c)) _
      rw [dropStep n M u v c h (net c (by simp)) hc]
      exact ih tail u v h

private def tick (v : Wire) (c : Comp) (i : Nat) :=
  if i=c.1 ∨ i=c.2 then max (v c.1) (v c.2)+1 else v i
private theorem delay (n : Nat) (cs : List Comp) (u v : Wire) (h : ∀ j,u j ≤ v j) :
    ∀ j, (cs.filter (keep n)).foldl tick u j ≤ cs.foldl tick v j := by
  induction cs generalizing u v with
  | nil => exact h
  | cons c cs ih =>
    by_cases test : keep n c = true
    · simp only [List.filter_cons,test,ite_true,List.foldl_cons]
      apply ih
      intro j
      unfold tick
      split
      · exact Nat.succ_le_succ (max_le_max (h _) (h _))
      · exact h j
    · simp only [List.filter_cons,test,ite_false,List.foldl_cons]
      apply ih
      intro j
      apply (h j).trans
      unfold tick
      split
      · rename_i eq
        rcases eq with rfl | rfl <;> omega
      · rfl

private theorem leFold (xs : List Nat) (j : Nat) (h : j ∈ xs) : j ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
private theorem foldLe (xs : List Nat) (k : Nat) (h : ∀ j ∈ xs,j ≤ k) : xs.foldr max 0 ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact max_le (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))
end RemoveLastWire
open RemoveLastWire
theorem Bounds.depth_mono : Bounds.depth_mono.Statement := by
  intro n L small cs net sorts
  let sub := cs.filter (keep n)
  have legal : IsNetwork n sub := by
    intro c hc
    obtain ⟨inCS,pass⟩ := List.mem_filter.mp hc
    have pair : c.1 < n ∧ c.2 < n := of_decide_eq_true pass
    exact ⟨pair.1,pair.2,(net c inCS).2.2⟩
  have sorted : LeapsInBounds.SortingNetwork.Sorts n sub := by
    intro v i j ij jn
    let M := ((List.range n).map v).foldr max 0
    let u : Wire := fun k => if k < n then v k else M
    have agree : agrees n M u v := by
      refine ⟨fun k hk => if_pos hk,by simp [u],?_⟩
      intro k hk
      exact leFold _ _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    have sim := (simulation n M cs net u v agree).1
    have out := sorts u i j ij (by omega)
    rw [sim i (by omega),sim j jn] at out
    exact out
  apply (small sub legal sorted).trans
  apply foldLe
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have lt := List.mem_range.mp hj
  have cmp : steps sub j ≤ steps cs j := delay n cs (fun _ => 0) (fun _ => 0) (by simp) j
  exact cmp.trans (leFold _ _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))

theorem Bounds.depth_6 : Bounds.depth_6.Statement := Bounds.depth_mono 5 5 oddWireDepth
