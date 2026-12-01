import Bounds.Statements
import Mathlib.Tactic.FinCases

/- Mathematical witness: Marijn Heule (2017), Spiky Rose; the nine-colour
   transcription reconstructed by tomo3141592653 (Ayumu), Leaps in Bounds,
   certificates/van-der-waerden/van-der-waerden-9-3-lower-764.txt,
   git c8c34361d6029d07561d1ce1cfe7a6fb927da024. This proves an existing
   published bound. The bitmask verification and formalization below are new. -/
namespace DxRose
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private def b0 : Nat := 1483488423435852047093475432335036306894328665810063287863475342624105054102195846847508873114178332033277209572930600633361408355975425727908574758978133062037044621108023247571304052535405193977456506042003706671418784753665
private def b1 : Nat := 6159282171691561671390312590602465984048247004580384614264585550616736297062302155834752551917733582481027932524797561905610947350889281250904874619754340779209992784168214300062515914495090489792686657515425969864422757488395264
private def b2 : Nat := 746106076441674909930514849185387562678022890420401718648788450150441394025130192916211550611806942370120111664993691469442568994175641860996358590422402227161001496435035787228801220725191894131683736792840222566929873768520
private def b3 : Nat := 189516459102657465416745116018748407790449659465396132743504634751868187228370781603670243042545456636170929068988699541774651950371802103363263866973186480426746656650248029380779649655951395938384343162377766698828655120089600
private def b4 : Nat := 14403684295440123617852560420946043907340729681943924157332788985999776987490896272858068793829252466613711064732695203487874208854778530626173046810417634119552797792181993696730574200277087760975653808972530819687637328472899634
private def b5 : Nat := 47483559161144272398267751935725892092147220939043351677752616376087887764950301056326706111140438836079002212312943730046139198517069302150350706304246099643113733256153903641134462625110958214090874267432835057173779672203392
private def b6 : Nat := 3417218514003917045674480642214857175792669367580847842987117029868925587230937718016435096694397073753837011671026799212514279643148385224395493851925967404733643222039752386608742690411407823894027630029492798329189905920458752
private def b7 : Nat := 23689546108194032013055375985769478830514482649401039218640514424131518190714953523717619399730168187711207486183770167193215610550679522286868102396170350975945059213523212093164268967681790778439813758657923341826856088240388
private def b8 : Nat := 24273086244389678591703163126468073582013358266181541494864474592483791260032978188907215544476677264169801039268103135355745629792982050635771174453915964830307780707024130960894078884281860584108076456854886691557083832760942592
private def mask (i : Fin 9) : Nat := if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else if i = 3 then b3 else if i = 4 then b4 else if i = 5 then b5 else if i = 6 then b6 else if i = 7 then b7 else b8
private def pick (x : Nat) : Fin 9 := if (b0.testBit x) = true then 0 else 
  if (b1.testBit x) = true then 1 else 
  if (b2.testBit x) = true then 2 else 
  if (b3.testBit x) = true then 3 else 
  if (b4.testBit x) = true then 4 else 
  if (b5.testBit x) = true then 5 else 
  if (b6.testBit x) = true then 6 else 
  if (b7.testBit x) = true then 7 else 8
private theorem covered : b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 = 2^763-1 := by decide +kernel

private theorem hit {x : Nat} (hx : x < 763) : (mask (pick x)).testBit x = true := by
  have cover := congrArg (fun n : Nat => n.testBit x) covered
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true hx] at cover
  unfold pick
  split_ifs <;> simp_all [mask]

private def noTriples (b : Nat) : Bool :=
  (List.range 381).all fun j => decide ((b &&& (b >>> (j+1)) &&& (b >>> (2*(j+1)))) = 0)
private theorem t0 : noTriples b0 = true := by decide +kernel
private theorem t1 : noTriples b1 = true := by decide +kernel
private theorem t2 : noTriples b2 = true := by decide +kernel
private theorem t3 : noTriples b3 = true := by decide +kernel
private theorem t4 : noTriples b4 = true := by decide +kernel
private theorem t5 : noTriples b5 = true := by decide +kernel
private theorem t6 : noTriples b6 = true := by decide +kernel
private theorem t7 : noTriples b7 = true := by decide +kernel
private theorem t8 : noTriples b8 = true := by decide +kernel

private theorem empty (c : Fin 9) {d : Nat} (hd : 0 < d) (hu : d ≤ 381) :
    mask c &&& (mask c >>> d) &&& (mask c >>> (2*d)) = 0 := by
  have h : noTriples (mask c) = true := by
    fin_cases c
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
    · exact t6
    · exact t7
    · exact t8
  have hd' : d-1 ∈ List.range 381 := List.mem_range.mpr (by omega)
  have hj := List.all_eq_true.mp h (d-1) hd'
  have he : d-1+1 = d := by omega
  simpa only [he,decide_eq_true_eq] using hj

theorem certified : Bounds.vdw_low_9_3.Statement := by
  refine ⟨pick, ?_⟩
  rintro ⟨a,d,hd,hu,hm⟩
  change a + 2*d < 763 at hu
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  simp only [Nat.one_mul] at h1
  have ha := hit (x:=a) (by omega)
  have hb := hit (x:=a+d) (by omega)
  have hc := hit (x:=a+2*d) hu
  rw [h1] at hb
  rw [h2] at hc
  have hz := congrArg (fun b : Nat => b.testBit a) (empty (pick a) hd (by omega))
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hz
  rw [Nat.add_comm d a,Nat.add_comm (2*d) a,ha,hb,hc] at hz
  contradiction
end DxRose
theorem Bounds.vdw_low_9_3 : Bounds.vdw_low_9_3.Statement := DxRose.certified
