import Bounds.Statements
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open LeapsInBounds.Schur
/-!
Four-color Schur bound at 45. Relabeling the colors on the first five integers
leaves four initial cases. A forced color is propagated immediately. At a fork,
the certificate supplies the next integer and separate advice for the children.
The soundness theorem quantifies over arbitrary advice. Concrete subtrees are
discharged by kernel reduction.
-/ 
namespace SchurMasks
private abbrev F := Fin 4
private structure Bag where
  used : Nat
  rev : Nat
  ban : Nat
private structure State where
  a : Bag
  b : Bag
  c : Bag
  d : Bag
private def get (s : State) (v : F) := match v with
  | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d
private def put (s : State) (v : F) (b : Bag) : State := match v with
  | 0 => {s with a:=b} | 1 => {s with b:=b} | 2 => {s with c:=b} | 3 => {s with d:=b}
private theorem get_put (s : State) (v w : F) (b : Bag) : get (put s v b) w = if w=v then b else get s w := by
  fin_cases v <;> fin_cases w <;> rfl
private def bit (i : Nat) := 2^i
private def push (x : Nat) (b : Bag) : Bag :=
  ⟨b.used ||| bit x,b.rev ||| bit (45-x),
    b.ban ||| (b.used <<< x) ||| (b.used >>> x) ||| (b.rev >>> (45-x)) |||
      bit (x+x) ||| (if x%2=0 then bit (x/2) else 0)⟩
private def Admissible (f : Nat → F) (v : F) (b : Bag) :=
  (∀ i, b.used.testBit i=true → 0 < i ∧ i ≤ 45 ∧ f i=v) ∧
  (∀ i, b.rev.testBit i=true → i < 45 ∧ f (45-i)=v) ∧
  (∀ i, 0 < i → i ≤ 45 → b.ban.testBit i=true → f i ≠ v)
private theorem powerBit (i j : Nat) : (bit i).testBit j = decide (i=j) := by
  simp [bit,Nat.testBit_two_pow,eq_comm]
private theorem preserve (f : Nat → F) (no : ¬HasMonoSum 4 45 f) (x : Nat)
    (pos : 0 < x) (le : x ≤ 45) (b : Bag) (old : Admissible f (f x) b) : Admissible f (f x) (push x b) := by
  obtain ⟨u,r,forbid⟩ := old
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [push,Nat.testBit_or,Bool.or_eq_true,powerBit,decide_eq_true_eq] at hi
    rcases hi with h|rfl
    · exact u _ h
    · exact ⟨pos,le,rfl⟩
  · intro i hi
    simp only [push,Nat.testBit_or,Bool.or_eq_true,powerBit,decide_eq_true_eq] at hi
    rcases hi with h|rfl
    · exact r _ h
    · exact ⟨by omega,by rw [show 45-(45-x)=x by omega]⟩
  · intro i p l hi eq
    simp only [push,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq,powerBit] at hi
    rcases hi with (((((h|h)|h)|h)|h)|h)
    · exact forbid i p l h eq
    · obtain ⟨_,_,e⟩ := u _ h.2
      have same : x+(i-x)=i := by have := h.1; omega
      exact no ⟨x,i-x,pos,(u _ h.2).1,by simpa only [same] using l,e.symm,by simpa only [same] using eq⟩
    · obtain ⟨_,lim,e⟩ := u _ h
      exact no ⟨x,i,pos,p,by simpa [Nat.add_comm] using lim,eq.symm,by simpa [Nat.add_comm] using e⟩
    · obtain ⟨lim,e⟩ := r _ h
      have j : 45-(45-x+i)=x-i := by omega
      have same : i+(x-i)=x := by omega
      rw [j] at e
      exact no ⟨i,x-i,p,by omega,by simpa only [same] using le,eq.trans e.symm,by simpa only [same] using eq.symm⟩
    · subst i
      exact no ⟨x,x,pos,pos,l,rfl,eq⟩
    · split at h
      · rename_i ev
        rw [powerBit,decide_eq_true_eq] at h
        have same : i+i=x := by omega
        exact no ⟨i,i,p,p,by simpa only [same] using le,rfl,by simpa only [same] using eq.symm⟩
      · simp at h
private def good (f : Nat → F) (s : State) := ∀ v, Admissible f v (get s v)
private def add (s : State) (v : F) (x : Nat) := put s v (push x (get s v))
private theorem goodNext (f : Nat → F) (no : ¬HasMonoSum 4 45 f) (s : State) (h:good f s)
    (x : Nat) (pos:0 < x) (le:x ≤ 45) : good f (add s (f x) x) := by
  intro v
  rw [add,get_put]
  split
  · rename_i eq; subst v; exact preserve f no x pos le _ (h _)
  · exact h v
private def valid := 70368744177662 -- bits 1 through 45 inclusive
private theorem validAt (i : Nat) (h : valid.testBit i=true) : 0 < i ∧ i ≤ 45 := by
  have limit : i < 46 := by
    by_contra! big
    have hi := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show valid < 2^46 by decide) (Nat.pow_le_pow_right (by decide) big))
    simp [hi] at h
  by_cases z:i=0
  · subst i; exact False.elim ((by decide : valid.testBit 0 ≠ true) h)
  · omega
private def dead (u : Nat) (s : State) := (u &&& valid) &&& s.a.ban &&& s.b.ban &&& s.c.ban &&& s.d.ban
private theorem live (f : Nat → F) (s : State) (h:good f s) (u : Nat) : dead u s=0 := by
  by_contra ne
  let i := (dead u s).log2
  have bad := Nat.testBit_log2 ne
  change (dead u s).testBit i=true at bad
  simp only [dead,Nat.testBit_and,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨⟨⟨_,v⟩,aa⟩,bb⟩,cc⟩,dd⟩ := bad
  have ⟨p,l⟩ := validAt i v
  have vbad := (h (f i)).2.2 i p l
  generalize eq : f i=j at vbad ⊢
  fin_cases j
  · exact vbad aa rfl
  · exact vbad bb rfl
  · exact vbad cc rfl
  · exact vbad dd rfl
private def zeroBag : Bag := ⟨0,0,0⟩
private def zero : State := ⟨zeroBag,zeroBag,zeroBag,zeroBag⟩
private theorem initial (f : Nat → F) : good f zero := by
  intro v
  fin_cases v <;> simp [Admissible,zero,zeroBag,get]
private def clip (q : Nat) := if 0 < q ∧ q ≤ 45 then q else 1
private theorem clipOk (q : Nat) : 0 < clip q ∧ clip q ≤ 45 := by unfold clip; split <;> omega
private def forced (u : Nat) (s : State) : Nat :=
  let a:=s.a.ban; let b:=s.b.ban; let c:=s.c.ban; let d:=s.d.ban
  u &&& (((a &&& b) &&& (c ||| d)) ||| ((c &&& d) &&& (a ||| b)))
private def given (p h : Nat) := clip (if p=0 then h%64 else (p ^^^ (p &&& (p-1))).log2)
private def firstFree (a b c : Bool) : F := if !a then 0 else if !b then 1 else if !c then 2 else 3
private def shadeFor (s : State) (x : Nat) := firstFree (s.a.ban.testBit x) (s.b.ban.testBit x) (s.c.ban.testBit x)
private def flagFor (a b c d : Bool) (j : F) := match j with
  | 0 => a | 1 => b | 2 => c | 3 => d
private theorem fromThree : ∀ a b c d : Bool, ∀ j : F,
    ((a && b) && (c || d) || (c && d) && (a || b))=true → flagFor a b c d j=false → firstFree a b c=j := by decide +kernel
private theorem shadeEq (s : State) (u x : Nat) (j : F) (h : (forced u s).testBit x=true) (free : (get s j).ban.testBit x=false) :
    shadeFor s x=j := by
  simp only [forced,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true] at h
  apply fromThree _ _ _ (s.d.ban.testBit x) j
  · exact h.2
  · fin_cases j <;> exact free
private def splitWord (h : Nat) : Nat × Nat :=
  if h%2=0 then (0,h/2) else if (h/2)%2=0 then (h/4,0) else
  let tag := (h >>> 3)%256
  let width := if tag=255 then (h >>> 11)%65536 else tag
  let p:=if tag=255 then h >>> 27 else h >>> 11
  if h.testBit 2 then (p >>> width,p) else (p,p >>> width)
private def divide (a b : Bool) (h : Nat) : Nat × Nat :=
  if a then (if b then splitWord h else (h,0)) else (0,h)
private def branches (a b c d : Bool) (fn : F → Nat → Bool) (h : Nat) : Bool :=
  let outer := divide (a || b) (c || d) h
  let first := divide a b outer.1
  let last := divide c d outer.2
  (!a || fn 0 first.1) && (!b || fn 1 first.2) && (!c || fn 2 last.1) && (!d || fn 3 last.2)
private theorem branchesBad (a b c d : Bool) (fn : F → Nat → Bool) (j : F)
    (ok : flagFor a b c d j=true) (refute : ∀ v,fn j v=false) (h : Nat) : branches a b c d fn h=false := by
  fin_cases j <;> simp_all [flagFor,branches]
private def cert : Nat → Nat → State → Nat → Bool
  | 0,_,_,_ => false
  | k+1,u,s,h =>
    if dead u s ≠ 0 then true else
    let p:=forced u s
    let x:=given p h
    if p=0 then
      branches (!s.a.ban.testBit x) (!s.b.ban.testBit x) (!s.c.ban.testBit x) (!s.d.ban.testBit x)
        (fun v z => cert k (u ^^^ bit x) (add s v x) z) (h/64)
    else if p.testBit x then cert k (u ^^^ bit x) (add s (shadeFor s x) x) h else false
private theorem certSound (f : Nat → F) (no : ¬HasMonoSum 4 45 f) (k u : Nat) (s : State)
    (ok : good f s) (h : Nat) : cert k u s h=false := by
  induction k generalizing u s h with
  | zero => rfl
  | succ k ih =>
    let x:=given (forced u s) h
    have limits : 0 < x ∧ x ≤ 45 := clipOk _
    have allow : (get s (f x)).ban.testBit x=false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      exact (ok _).2.2 x limits.1 limits.2 bad rfl
    rw [cert,if_neg (fun e => e (live f s ok u))]
    dsimp only
    change (if forced u s=0 then _ else if (forced u s).testBit x then _ else false)=false
    split
    · apply branchesBad _ _ _ _ _ (f x)
      · generalize hx : f x=j at allow ⊢
        fin_cases j <;> simpa only [flagFor,get,Bool.not_eq_true'] using allow
      · intro v
        exact ih _ _ (goodNext f no s ok x limits.1 limits.2) v
    · split
      · rename_i present
        rw [shadeEq s u x (f x) present allow]
        exact ih _ _ (goodNext f no s ok x limits.1 limits.2) h
      · rfl
private def Impossible (s : State) : Prop := ∀ f, ¬HasMonoSum 4 45 f → good f s → False
private theorem detected (k u : Nat) (s : State) (h : Nat) (found : cert k u s h=true) : Impossible s := by
  intro f no ok
  rw [certSound f no k u s ok h] at found
  contradiction
private theorem branchImp (s : State) (x : Nat) (p : 0 < x) (q : x ≤ 45)
    (branches : ∀ v : F, (get s v).ban.testBit x=false → Impossible (add s v x)) : Impossible s := by
  intro f no ok
  have free : (get s (f x)).ban.testBit x=false := by
    apply Bool.eq_false_iff.mpr; intro bad
    exact (ok _).2.2 x p q bad rfl
  exact branches (f x) free f no (goodNext f no s ok x p q)
private def feasible (a b c d e : F) : Prop :=
  a≠b ∧ b≠d ∧ ¬(a=c ∧ d=a) ∧ ¬(a=d ∧ e=a) ∧ ¬(b=c ∧ e=b)
private instance (a b c d e : F) : Decidable (feasible a b c d e) := by unfold feasible; infer_instance
private theorem canon : ∀ a b c d e : F, feasible a b c d e →
    ∃ p : Equiv.Perm F, p a=0 ∧ p b=1 ∧
      ((p c=0 ∧ p d=2) ∨ (p c=1 ∧ p d=0 ∧ p e=2) ∨ (p c=1 ∧ p d=2) ∨ p c=2) := by decide +kernel
private theorem k3 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨100,10445360463872,7578⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := detected 39 70368744177280 _ 0xd1b076701fb068f9e261cdb2d66a00769165e633e0fd003f910160e69b07289b1b413076c0d07eda3b3c71183b55183f309a2b509a6a50a590fed924c0f6a2bf2461d380fda2268503b34999e6cd2498148901b1c6e2535ae194189a281da424a2c0b37452a2b2f1707f11b3ef01b3e0ee212696c59ae78f20140ed8140edc3e72cd9014bffe71c320eda1c34b0733c8af8e30741fac6aca1eac1ed41e281da248c87738b03b5d5b9858a0772404c7fd945c1a0ece1a8839b431803d9e5c503b347f9224aad270f37448e5a1e0fd52e690a444d6475ac0265fed0406c1db85491b0e6995385c7a987b6c91e734603b5052c1e1e1ccc1a0fdb222839a8cad0368ca0c0768269c24b09a88887324d99f06d0971e3039aa3d303da23c1f96320ecf1e0fc937ea093c3c1fb65048f0e6c8c121cd26b650091fff3862aaa0c600fe88f220eda1feb1a28546249273862b8f201dd65a2824c96120ecf34eabdf2852b9707e6182a3150779a92bbc52a24a8a713f480723ff9609b7ffc7 (by decide +kernel)
private theorem k4 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨68,9345848836096,4378⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := detected 39 70368744177280 _ 0x121e1e0ed5284c703f8099b42ca03b5861f1e2ad54568971c381db4301da67dca1678b9a0e66914c1858f03f389ba858783b4460d344460e32c5140e6c39367dba65e6434543bae74b0773462787b39d7a461488960ee50d07650d0e3239d51464903f58e920e66a2b30997240fc9990eea0a5658240ed42f663ff2c054fff8e1c783b787a907f58a8a1e74399a34a8b07e90a2d6a1726481d9448b8772c6940e6ab2730047ffd8e18301fb42c1da22c8ab113460579c79d318ac1c70ef4ae5a041b139014202ade1cbc1fca1c80f03f7091207efa6a6f144534d0ef58831339c535f4e944c59acaacf14c040a03f60c105e2e3aca9b1c5c399e601da48bd6ace613180ed13c0fda18c054f0eb3c62d0f551ee50a18a8301d9a58d7a5b5c71ac8301da844b8737cc8a07699e076b9bb588132e3080e33f09960789fec9 (by decide +kernel)
private theorem k5 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744177280 _ 0x2c281da854e20156e8f4c5a223cd22c0ed02a40c83f4c70e07e88f590f6532b34aae8a510f6c9430b4ac481fb25fd01868d03b4558b99d6bc938a6be3d583da89254483b44a03b5cdf98253850d0eee894f0f6915321cd66d680082fff2cd11220fcb16a41ed01cbe4c1da44ec914a460483b4cb99a28baf9207e4894b2c2cd05563c58b07eb0907e71f350717149651343daa44783b54b933247a68b07690b07e51fb4313980483ffca298f2a1dd01e981fda16ac401da23c1db47fca2a989e3c1fb2456460b35052a07f2ddba45ca92205169405fa23c1d98515c603b80803b48a83f4d5f9588cd26a42c1dac508150765933445ae1107e91a229ea02ed656e68c53160fda2231583fa4787a60c07e914356814076556738060bff92073bfec7 (by decide +kernel)
private theorem k2 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k3
  · exact fun _ => k4
  · exact fun _ => k5
private theorem k7 : Impossible ⟨⟨4106,21998822490112,16820820⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744173216 _ 0x19347c1dc039783db064a9707640dc1c7c1dc0445950e69173abcb83cd074e39b64696032541da43ede3029683da21cb0772e558a160eda241d283faa8ccf204c903f1cb03f709190e0ed12a5acf1ea45898eb6101c28401faa4c7175416e523b1b2c047bff8a41103b58d83b388190ee5132a0fcb144c3b8a2898771c383b3f2d9a546a3a90a07e28a1a1ccb142d1459a8292ca83b5c9da01c98d076b9307e5922e0ecb1f6c100767c370aae4c1fb8481db014903b4c7d9e14a03b587daa14c2a854b0f6b8a5c0fe99207e3900767c333404dbffa20539ffc6a0388a455ca8b358713640a0ed92c383ba48dcc120771054e222cd7400fd05e65122c0edd2014399c34b0735cc974d0a543b946ad3a3e58e5f5c28501f9a2940b8b32c0fda6fe3855c280ed50e5839b03850e0769074a0fe8a3334383b4ed59e060bfec9 (by decide +kernel)
private theorem k9 : Impossible ⟨⟨65546,21990769426432,4295663956⟩,⟨68,9345848836096,4378⟩,⟨4112,2207613190144,16843076⟩,⟨256,137438953472,65552⟩⟩ := detected 38 70368744107680 _ 0x204e1c0fca1c929e8e3fcb24c0641f8e5c7873451b8a3d291c29b141dc90e38483f149bbc6488735a4db014283b1cd18571e79cf1a57160edb1c615c59a669018156c9914b696141da66cd1c2ea961c92ae1cc248b36c3aba5278fb4c2a20a0fd24b14a61ecf34aad90ac264bac2c2aca5b140fcb26c6d1014fff614c87600e0ed10a0ed712a4948e24287738f9b6484ac8938ba2cd13de59548141dc0284a922aa8fb4575a602b1fecd (by decide +kernel)
private theorem k10 : Impossible ⟨⟨10,21990232555520,84⟩,⟨65604,9346385707008,4299445530⟩,⟨4112,2207613190144,16843076⟩,⟨256,137438953472,65552⟩⟩ := detected 38 70368744107680 _ 0x1c583b1a0ecf0e2c1da23fe20e341da63fe60e2c1da22c887788f9a81c583b160ed10e2c1d9e3fde61f4151e0ecd1fed07260ec683b3cc5d84c383b3498707668fb6838d0769a626f4437805910761c1daa1c683b4c7fcc1c583b447fc41c683b4c7db01c583b446910ef11f35038d0762c1da263e816341d9ecc4fde0e341da6989bc00383fedc2254383b3438707668ff6838d0761c1da263e816341d9e3fde16441d8f076a87160ed11ff10b1a0ecf1fef48f603870766930e0ecd1f6d27f8038d07698ff983a68b076887160ed11f712bb50098bfdc88c983b160ed9164c1d8b076c98b8838b2e0ed526f50b260ec583b645930762c1db262e2737005262c1f93076c8b0e0eca83b4cc5c0f4e4161c1d8d07698b0e0ec683b4cc5c0e6da0e141d96921c1da67fe6165c1d8d07698b2e0ec683b4cc5c82c383b1a0ed3161c1d8d076998b91cdc02cb83b2a0ed3161c1d95076998b81cfb402f7fed42a1c1d930771a32a0ec983b64c5b81c597076a937a85990765c1daa2cc83b260ed5316e39b80885076a8b0a0ed51f7527b505930ef300d6ffbb078b076541dae62de269aa21c1f8a5d1ca83f21e5b0b601aafff9c353c283b2c9fac1d7c383f2c7238f16e697076a9f4d2a4477984b160ec7261d2c599e9cc9ed69095b3e25943d9e54b8d3e1ccb0e5c398f450e0fd13254d5a644783b54883b0e0ecd49671a2878c87334d2487f3cd2a9b2634919705d601afff6354c483b3c2a78b16e90d26141d96241d9e7cce1c9a15343da62cd98b5216383b8a24d58e0249feca (by decide +kernel)
private theorem k8 : Impossible ⟨⟨10,21990232555520,84⟩,⟨68,9345848836096,4378⟩,⟨4112,2207613190144,16843076⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k9
  · exact fun _ => k10
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k12 : Impossible ⟨⟨1048586,21990266109952,1099522770004⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨4352,146028888064,17891408⟩⟩ := detected 38 70368743124640 _ 0xe2c1d94d02c1d92245223438dc161c1dac2528b9b0a1391c534270bb2c38a0e6e121238383b5928d5b148c516d8243873982a3b4131e6f180a0ee41f710b1e8a251c3f94b68898738d77be152248d122c578e78d70148ffe1d38283f4900a07633cf3c9e5c59aa2d28383b34783b54e03b155f92257c6890e638945160fc7145cd35b0a9e141d96141dc4a01fbeafd7ddee80e77ff6450b240fec1e0edf249c241fba4edb1c7d303ba09b8e2490707e787076507120ecb61632febbf34cd26633a3c79f0ee70e4a49176385ab1f07ed1731c2ad0e166809475a0a0ece2ff08085ffb3428b0766a20ab4d2387bc22c703b6c7fc6141da0156960f239d4b0feda373c50e1a0edc140fc73e6b80a1ffb540f33fd896c0aac1ed5128e1edb1a948e591448b738f9be34903b245074559143cd5128e1edb756b8532141d9e2870507678fb6c5160a0fc726ebca72c5228507e48a07ee8d0a1ce520141fa41c90778e71a604edfed1 (by decide +kernel)
private theorem k14 : Impossible ⟨⟨16394,21992380039168,268609748⟩,⟨1048644,9345882390528,1099583214874⟩,⟨16,2199023255552,260⟩,⟨4352,146028888064,17891408⟩⟩ := detected 37 70368743108256 _ 0x115a1a0ed3128e1fd2129a3488774cb9ac5cd910766850a0ed51a4ccf5d628e9c07ef0a07e48a1e0ed51f6d0f121dc51b28cb (by decide +kernel)
private theorem k15 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1048644,9345882390528,1099583214874⟩,⟨16400,2201170739200,268699012⟩,⟨4352,146028888064,17891408⟩⟩ := detected 37 70368743108256 _ 0x48d0763c1da224683b1e0ed13170091a0ec783b4448d0763c1da262e0736e091a0ec783b44c5d044783b5448f076a8fba93db024883b1e0ed512441d8f076a98b8048f07688ff8a8fd81c783b125439a614e8f076893789bfb41c88707e98907679f77878d07698ff98ca3930768891e0ed51ff12bb4048d0763c1da224683b1e0ed13170091a0ec783b44c5d03c483b4c7fcc24483b3c7fbc24783b4448f076a8fba93da064683b1e0ed1129e341da64fe6696e0f511e0ed5123c1daa3eea576c012bfff904910762c1daa24783b0a0ed33170090a0ed31ff3091e0ec683b4c48f076341da662e0736d111e0ed5123c1daa3eea4f6c09160ed11ff10b120ecf1fef05123c1daa44783b547fd4acec1e341da69899a024883b1e0ed51e341da63fe61e341da63ed01e241da63fdc223c1daa24783b547dd49ed80121fff219120ecf223c39a0253cd83f220ed3396f094b2e0fc483b3ce5b9a5e804aaff6b0d265448d1e1dc73b65050e1dd2 (by decide +kernel)
private theorem k16 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1048644,9345882390528,1099583214874⟩,⟨16,2199023255552,260⟩,⟨20736,148176371712,357630164⟩⟩ := detected 37 70368743108256 _ 0x91e0ec783b5448f07688ff8848d0763c1da262ca12341d8f076898fa078d07698ff98b8907678ff7868f0768891e0ed11f7127b40a8f076341da66c783b1a0ed3317417260ec483b3c48d076441dae62e873687bb804910763c1daa24683b1e0ed13170094f1a0ed327f317120ecf1fef091e0ed5123c1da23ee24f68009dffb903892e0fc483b3c48d0763c1da262e0168e5c1f8907679cba04a789076993f9848f0768891e0ed51f7527b4048d0763c1da224683b1e0ed1316539b709ac8f076a891e0ed51f752bb600923fdd82554c890761c383b2c7d9a2c383b320ed731740b1a0ec29d0e6b8b1a0ecc83b5cc5d0f4e6161c1d85590f6b8b0e0ecc83b5cc5d02c683b320ed716341d99076b98ba1cdcc01fffee22e341d9e3ed00a5cd83f0e0ecd423c1d93076c98b98297076341da662d0bc6f093ac66c1f9d0766a33e0ecc83b6cc5d07c683b320ed73172052e6c1f872e0ee11f66a87400497fdc01c587328129fffa42c98b0764852a2c1d924cd22e2c1d924c583b147da49fe416922c1d8a4c59307e4937497b947498770e60583f6d54bb9a3c483b4468b16b6241faa4ec4a5b28907e7a99bb669db40479fed6 (by decide +kernel)
private theorem k13 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1048644,9345882390528,1099583214874⟩,⟨16,2199023255552,260⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 14 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k14
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k15
  · exact fun _ => k16
private theorem k18 : Impossible ⟨⟨65546,21990769426432,4295663956⟩,⟨68,9345848836096,4378⟩,⟨1048592,2199056809984,1099528471812⟩,⟨4352,146028888064,17891408⟩⟩ := detected 37 70368743059104 _ 0x34683b4c883b9848d076341da663ec1a2c1da224583b447dc49fdc2a241d9e3fde1a341da69899c854583b444910e711f3804a78d0769a62e740d4f1a0ed3163c1da63ee657e9151e0ed1124439c464783b447dd4ddd6263c1db28a2d14783b349d8f0768b8b283a7aa8f07668f07f3051e0ecd404ce20e3c1da62c1fac1c58b07e713399bba4157c283b28793076c8fb585930e66911a1dde956033bffda0aa26c99707e541d9e14a9b1e0ec683b4cfdb8151ca9b1a9e1ecea687b4d5dc034683b1518d0767b511076b95076d911a0ecf1f61c2a68b34f1dd003affed8 (by decide +kernel)
private theorem k20 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨65604,9346385707008,4299445530⟩,⟨1048592,2199056809984,1099528471812⟩,⟨4352,146028888064,17891408⟩⟩ := detected 36 70368743058080 _ 0x28d0e0fc283b4c2870766af2d17b902931a0ec283b1ce1d834283b4c283b2c38d0e7605121dd21c1c283b2d616fadeb050e0ec9161c39a47cdc16141d8e143b10b3382890ee9050a0ec70e2c399c7dd6b470050a0ed20a0ec716141d8e3fce1c1c383b349bb414491121cce0a241d9e3ed25def00867fba07a2450a0fd2169a1ec7266c283b1c9b9d0ad8 (by decide +kernel)
private theorem k23 : Impossible ⟨⟨4456458,21990375161856,18760461879892⟩,⟨65604,9346385707008,4299445530⟩,⟨1048592,2199056809984,1099528471812⟩,⟨5376,180388626432,22347892⟩⟩ := detected 34 70368738601632 _ 0x122c1d8f076a89160ec783b54c5d824683b160ed112341d8d076998bb1cdb424483b160ed112241d8b076898bb048d0762c1da224683b160ed1317639b6bdd9c54483b3c7fbc24583b1e0ed52a2c1d9e3fde122c1d8f076a98f3858f076a891e0ed51f7527bb0040ffdb024583b1e0ed512341d8b076898b6858f076a891e0ed51f7527b6088f076a891e0ed51f7509220ec783b54c7b054583b447fc582ce2e241d9e3fde01d5ff7209220ec783b5448b07688ff8848b0763c1daa62ec223c1daa24783b547dd49ed8122c1d8f076a891a0ec583b44c5b424583b1e0ed5122c1d8f076a98b69cdb1efe4125c483b3c9bbc0485ffdc12b23c1daa24783b547dd424783b1e0ed531f2091e0ec483b4c497076241da662e473ec092e0ec483b4c4910763c1daa62d8737615160ed11ff119120ecf1fef0757120fc883b4cb8907678ff785a88907e3c1daa72d8b36e092e0ec283b4c989076241d9662da2e241d9e3fde26b2241f8f076a9cb63b79c0787fee01eb23c1daa24783b547dd4aee8 (by decide +kernel)
private theorem k24 : Impossible ⟨⟨262154,21990366773248,68722262612⟩,⟨65604,9346385707008,4299445530⟩,⟨5242896,2199065198592,23089828400388⟩,⟨5376,180388626432,22347892⟩⟩ := detected 34 70368738601632 _ 0x24783b1a0ed30ea23c1daa4fea121c1da23fe212341d87076898f90b8907678ff7838f076241da61c783b1a0ed3316e07511e0ed527f517120ecf1fef6db3838f076341da634383b447fc41c783b1a0ed331f217120ecf1fef07511e0ed527f509120ec683b4c48f076341da662dc0ea23c1daa4fea2e241d9e3fdedbe700fbffbb048d076341da61c683b1a0ed3316709591e0ed527f517120ecf1fef091a0ec483b4c4ac8f076a93fa8b8907678ff7a67b824583b447fc41c683b1a0ed31a1c1da23fe212341d87076898f9048d076341da624683b0e0ed1317239f385a88f076a93fa8b8907678ff78063ffdd806cbffe00e3c1d8d07698d0e0ed11ff1091a0ec383b44c7c81c683b0e0ed10e341da63fe61a1c1da23fe291ee111e0ed51ff5171a0ec483b3c489076341da662e0123c1d8d076998b7088f076a8ffab979c24683b120ed312341d8d076998b7048f076341da662e02e241d9e3fde0e341d8d0769871e0ec683b4cc5c0e6ce223c1daa3fea121c1da23fe2123c1d8f076a97120ecf1fef30f9008efffd8098ffee80e141d850769870a0ec283b4cc5d81c783b0a0ed30e3c1d85076998bb1cdc01c88f076a937a838507698ff98287120ecf26ef070a0ec283b4c38f076141da662e0223c1daa3fea0e141da63fe616241d9e3fde0103ff6e071e0ec283b4c38507698ff98293220fd526f54c3a038d0e670d161de21e2c3bc8077fffda0e963c1daac83d44783b549fd4ced8 (by decide +kernel)
private theorem k22 : Impossible ⟨⟨262154,21990366773248,68722262612⟩,⟨65604,9346385707008,4299445530⟩,⟨1048592,2199056809984,1099528471812⟩,⟨5376,180388626432,22347892⟩⟩ := by
  apply branchImp _ 22 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k23
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k24
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k25 : Impossible ⟨⟨10,21990232555520,84⟩,⟨65604,9346385707008,4299445530⟩,⟨1310736,2199191027712,1443130066692⟩,⟨5376,180388626432,22347892⟩⟩ := detected 35 70368742795936 _ 0x48b0763c1daa24583b0a0ed7317409160ec783b5448b0763c1daa62e8737109160ec783b5448b076341dae62e8122c1d8f076a89160ec783b54c5d0e6e2f76e15572a0ed327f309160ec683b5c48b076341dae62e812441d8f076a89220ec783b54c5d0e6e22e541da63fe60127ff700b1e0ec283b4c48b076141dae62e8163c1d89076989160ec783b54c5d0e6e2163c1d9507698b1e0eca83b4cc5d0e6dc163c1d9507698b1e0eca83b4cc5d0e6e001ffff7209320ec783b544990763c1daa62e82e541da63fe6123c1d950769891e0ed51ff50f2a0ed31ff348f8048b0763c1daa24c83b1e0ed5317009320ec783b54c5d0253ca83b4c9fcddadc12641d97076a89320ecb83b54c5c024b83b547fd42c383b2a0ed3124c1daa3fea616e008afff780de7fdd82c583b1e0ed5162c1d8f076a98b8858b0761c1daa63de1a341da63fe616341d8507698b1a0ec683b4cc5c42c583b1a0ed331ef5ab9058b076141da62c583b1a0ed331710b1a0ec683b4cc5bd6aec162c1d8d07698b1a0ec683b4cc5bce6dc1aa62c1f95076b894f160fc683b4ce5bd06e00e2c983b2a0ed7387401e97fb684955316921fc3950e6ba7b605870763c1daa253c683b4c9fcc1c583b0e0ed131f6071a0ecf1fef150e0ecd1fed0d4f1a0ed30e3c1da63ee6576c071a0ec383b443950761c1da262e02e341da61c783b4c7dcc9ed80e341d9e3fde1e341da63ee80133ff6e0b220ec383b545910761c1daa62e00e1c1da23fe2162c1d87076a8b220ec383b54c5c01c383b347fb546ec0e2c1d87076898f7038d07678ff783870766950e0ecd1f6d27ba03ab8d076993f980987fdc80a93fece (by decide +kernel)
private theorem k21 : Impossible ⟨⟨10,21990232555520,84⟩,⟨65604,9346385707008,4299445530⟩,⟨1048592,2199056809984,1099528471812⟩,⟨5376,180388626432,22347892⟩⟩ := by
  apply branchImp _ 18 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k22
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k25
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k19 : Impossible ⟨⟨10,21990232555520,84⟩,⟨65604,9346385707008,4299445530⟩,⟨1048592,2199056809984,1099528471812⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k20
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k21
private theorem k17 : Impossible ⟨⟨10,21990232555520,84⟩,⟨68,9345848836096,4378⟩,⟨1048592,2199056809984,1099528471812⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k18
  · exact fun _ => k19
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k11 : Impossible ⟨⟨10,21990232555520,84⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 20 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k12
  · exact fun _ => k13
  · exact fun _ => k17
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k6 : Impossible ⟨⟨10,21990232555520,84⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k7
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k8
  · exact fun _ => k11
private theorem k1 : Impossible ⟨⟨10,21990232555520,84⟩,⟨68,9345848836096,4378⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k2
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k6
private theorem k28 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨132,9070970929152,16946⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := detected 39 70368744176416 _ 0x6280b16b41fd31a0ecf1aa8341f90a45ec4162068399aa26ad81aa8341f90a45fce224079422a67059a42d10e2e0ed924513d0d9b2ec91a60795221cdc18ac1ed31a4d445b90207a6171de9171ea43c1db2208ac0b338aab1107e40c07e91fb52979602bffec5 (by decide +kernel)
private theorem k29 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨4,8796093022208,18⟩,⟨208,3023656976384,32014⟩,⟨0,0,0⟩⟩ := detected 39 70368744176416 _ 0x1c7174403b4841d0ef08c5e243828c242adc436f855d5c189e1fde1c301d9e7899beddc920b44d643dac4c1f8a4d703da4ced42080ba4a026b62cd50a4c39b2149ad9d388857aa141db2a8cc124564403f4cb890aa4a03dd664e026ffed812481d8a5c1dbe49643db62500807ebab17310aec8648a91d16e62726b4070c510a908459bc21803facbbda2038c8c077020076a8e510f6995204040731428c0e6c2675b099040141da42540b8b3644a413076d8907681fb3a759e05affecd3e301dd0481db658a0777462c1f243bc794076f0f07701bf6862c1c076f9d0766d1164039da2ab4ba2ed28e64121c201fb859857898f76955a0756881c0ee7955a5d203dd25de28f546030413c3da63d443f902140283b6c9f9c20403b5c283f3964ff98449a42d1007e91b75804b7ff92070ffecb (by decide +kernel)
private theorem k30 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨128,274877906944,16384⟩⟩ := detected 39 70368744176416 _ 0xa8c076b0516a6a23cdb16983828b0ee88c07e9a6b7478e443c1fbe301dac2d31205da4dad424701da2b490316090b75068111e0ed930201da43842c9d4f1e66115b28316078b348883b39558a14c270e38902cd23de580947fb248af2a90221dcc4f0a64483f5899b84d24883f3c9f9014c8507660e07eb081e40c8732d14d7bf74848907658b534517e6054c57176d08501214b873692c2a82c8bb61959dcbd40232ffe38603b70a9007e28e120edc1f679c07e40f490fe3d25204ab87f308900eeb2b74921b491c0ed618503b8a4d6cc83b24483f3862333e91960379fecd (by decide +kernel)
private theorem k27 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k28
  · exact fun _ => k29
  · exact fun _ => k30
private theorem k32 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := detected 39 70368744176288 _ 0x934241fa45480e07e49331cb0b076d0fb64d11300ec926668756380ecd200ede0e74b0ab5472c07076f0707699fb26d79e1cb270707658907e689076d0f240ec9303471f301c7396b5d0c96a094d2e0ed8511a0fd626241db43fce4058683f24b96f40895204cd0e1566991c545792c2cb28501dae34a8732c7b112322c1da8927ad18c6380e27ff303a798621c4039aa1d483fac1c7873507ad0e07e913b34398076d87076c8d341cd01a0ed56ee61718601db230b1215680757340ed02a5cd48be593340ed92ab21ecd346039905c3a0ede1a7439a68dd7245588bad0e600f67ab21267cd03b60a1a73649985c683b306ad07f4c60e0ee92f71c0707fd920763fec5 (by decide +kernel)
private theorem k34 : Impossible ⟨⟨4106,21998822490112,16820820⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨256,137438953472,65552⟩⟩ := detected 38 70368744172192 _ 0x78883b1c383b703a793166a11260ed5225439ac7cd82a401da007ee15076a0e2064559e8e248c2b2e6cc91426839aa76cb12241d9c4c1dacb4241fb040a8732ddb8a6d607a39007699207688e0e962cc975648eb00e461cd72839244910e6a17714711490eac5059a65d13963899028248d9e0209fecd (by decide +kernel)
private theorem k36 : Impossible ⟨⟨1048586,21990266109952,1099522770004⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨4352,146028888064,17891408⟩⟩ := detected 37 70368743123616 _ 0x42401daa641fbe601da69649916c6ac87b4d2cc03f755d92252310b07ee952675244870ee797365ed8a14283b1c803f8c6ab18490f7197f389278e076693b7c724b19a07f097f2c383b5c041ffd853e9e2c1fd08e1c807784b951a70c03b2c99b61d247161c48578a25391d347dae14a8773e2da6026dfed1 (by decide +kernel)
private theorem k38 : Impossible ⟨⟨65546,21990769426432,4295663956⟩,⟨1028,8830452760576,1052978⟩,⟨1048656,2748812623872,1099595601164⟩,⟨4352,146028888064,17891408⟩⟩ := detected 36 70368743058080 _ 0x170a0ec683b3cb85076341d9e62ec1a441da63fe60a341d910769851a0ec883b4cc5d8e6e40a341d890769990e0ec783b34c5d85c683b3c7fbd46e0321c1d8f07669b1a0ecf1fef190a0ec783b44c7c064383b1e0ecd31f20d0a0ec783b64c5d8024ffed23a3c1da23fe232141d8f0768990a0ec783b44c5c834483b4c7fcc74783b447fc414683b120ed33a3c1da23fe26170171a0ecf1fef150e0ed11f6900d2fff70b850763c1da25c283b1e0ed13176190a0ec783b44c850763c1da262ec7374170a0ec783b44b850763c1da262ec32141d8f0768990a0ec783b44c5d8e6e8f7720d220ed31ff31b1a0ecf1fef170a0ec783b44c850763c1da262e81a441da63fe62e141d8f0768990a0ec783b44c5d0e6e40127ff6e0d1e0ed51f693001efffba8bac8b0763c1da272d60a6c683b3c4a79616ef0536341d9e4c1fbc7ddc1aae341d9ebc5ee8dc6705161c1f9a4dda121c1da21d443fc454383b447dd83c983b5468f076a8fba93fa45c283b1a0ecf316b0d220ed31ff32d171a0ec783b44391320fcd26ed151a0ec883b4cc59d54dc2e4c1d8d076798b802a6a4951aae1fc683b3d41d0054ffed8 (by decide +kernel)
private theorem k41 : Impossible ⟨⟨67125258,21992380563456,4504700120643796⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨4352,146028888064,17891408⟩⟩ := detected 34 70368675932832 _ 0xb8b0761c1da25c583b0e0ed131720d220ed31ff317160ec383b44385076341d9e62e473f6071a0ecb1feb070a0ec683b2cb85076341d9662e60e141d9634883b4c7dac9eecd36c071a0ecf1fef071a0ec883b4c38507678ff7858707688ff8858d076441da61c283b3c7fbcc2d80e141d8d07678b0e0ed11ff10d220ed316441da63ee64f6c60b90b8507658ff580817ffb814583b0e0ed10e341d91076998bb058707688ff886870762c1daa34883b4c7fcc2c383b447fc522e40a2c1d87076885160ec383b44c5d814583b0e0ed131f20d220ed31ff372b702a68707e593f58b8707658d220ed31f6b05160ec383b44c5d81c683b3c7fbc14583b0e0ed131ee072a0ecb0e341da63ed64f7300b1ffb600fdffda45c683b2c69107698fb58a8b0761c1da262d80e341d965c383b2c7dac9ee40e341d9634883b4c7dac54583b0e0ed1316c48bb038d07678ff78b8b0761c1da262e60205fff0110a0ec683b2c885076341d9662e01e2c1daa3fea0a341d961c883b4c7dac9edc161c1da23fe2163c1d87076b8f160ed51ff530fb038d07678ff783930e690d1e0ec583b5438d07678ff7987cc04cdfee8 (by decide +kernel)
private theorem k43 : Impossible ⟨⟨83886090,21990235176960,5910975226064980⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨20736,148176371712,357630164⟩⟩ := detected 33 70368659155616 _ 0xaba924c1d8e641f8b222c1fae4ccd (by decide +kernel)
private theorem k45 : Impossible ⟨⟨71303178,21990241468416,4802667505789012⟩,⟨16843780,8830991728640,282596035809650⟩,⟨1048656,2748812623872,1099595601164⟩,⟨20736,148176371712,357630164⟩⟩ := detected 32 70368654961312 _ 0x130a0ec483b2c985076241d9662ec16241d8d076b8b120ec683b5cc5d8e6e416441d8d076b8b220ec683b5cc5d82c883b1a0ed716441d8d076b98bb1cdc9eee216541da63fe6164c1d8b076c8b260ec683b5cc5d82c983b1e0ed9164c1d8d076b98bb1cdc834e83b4c7fcc024ffede164c1d97076c8d3a0ed31ff30b260ec683b5cc5c946dc1a4c1d97076c98b8058d07625543da672d21a241d8b076a8b220ec683b5cc5c434583b160ed516441d8d076b98b89cda434583b0e0ed5164c1d8b076c98b89cfc82c983b1e0ed91a2c1d8b076a98b485930762c1db263e4b56f0d160ec583b54c5d86554683f4c9fcc2c683b32aa1ed3396e0b1a0ece83b4cc5c0068fffe8 (by decide +kernel)
private theorem k47 : Impossible ⟨⟨67371018,21990367297536,4521261248717652⟩,⟨16843780,8830991728640,282596035809650⟩,⟨5242960,2748821012480,23090096856332⟩,⟨20736,148176371712,357630164⟩⟩ := detected 31 70368654699168 _ 0x91a0ec383b4448d0761c1da262e812341d870768891a0ec383b44c5d0e6e436241d9e3fde12341d8f0768891a0ec783b44c5d06c483b3c7fbc54683b0e0ec912341d8f076898ba1cdc8024ffedc12341d870768891a0ec383b44c5d034483b4c7fcc6c483b3c7fbc24683b1e0ed112341d8f076898ba068907698ff9a8db8030fffe01a4c1d89076c8d120ed31ff3111a0ec483b4cc7c824683b1e0ed13170091a0ec783b44c5d03c983b547fd402affeec (by decide +kernel)
private theorem k49 : Impossible ⟨⟨335544330,21990233210880,94575595035320404⟩,⟨16843780,8830991728640,282596035809650⟩,⟨5242960,2748821012480,23090096856332⟩,⟨282880,148310589440,74445817556⟩⟩ := detected 30 70368386263712 _ 0x71a1c1d97076ca50e0ecb83b64c5d02d2930765c1db294983b2e0ed931743d39839f1a0fcb83b64f9d076341dae62e87a720946641f970766a72e0ecc83b6cc5d0f4e0 (by decide +kernel)
private theorem k51 : Impossible ⟨⟨1140850698,21990233112576,1229482709722636372⟩,⟨285279236,8830991859712,76861657838801266⟩,⟨5242960,2748821012480,23090096856332⟩,⟨282880,148310589440,74445817556⟩⟩ := detected 29 70367312521888 _ 0xd0e0ec783b646870763c1db262ec1a1c1d8f076c8d0e0ec783b64c5d8e6e81a4c1d8f076c8d260ec783b64c5d834983b1e0ed91a4c1d8f076c98bb1cdd1eee62e1c1d8d07678d0e0ec783b64c5d834383b1e0ed91a1c1d8f076c98bb1cdd034983b1e0ed91a4c1d8f076c98bb06930763c1db234983b1e0ed9317639ba3ddcc03fffee42e8c1d8d07678d3e0ec783b64c5d834b83b320edb1a5c1d99076d98bb1cdd1eee0 (by decide +kernel)
private theorem k52 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨285279236,8830991859712,76861657838801266⟩,⟨1078984784,2748821045248,1158574180137295116⟩,⟨282880,148310589440,74445817556⟩⟩ := detected 29 70367312521888 _ 0x2850765870761c1dae2c283b120ed931760b0e0ec683b5c5870762c1db262ec737505161c1d8d076b8b0e0ec683b5cc7d814383b0e0ed71a141d89076c98bb1cfd5fce816141d89076c8b0a0ec483b64c5d82c983b160ed9164c1d8b076c98bb1cdd414483b1a0ed746241d8d076b98bb0589076341dae2c483b1a0ed7317639babddd003fffee60a1c1d87076b8b0a0ec483b64c5d82c383b1a0ed7161c1d8d076b98bb1cdd414383b0e0ed7461c1d87076b98bb0587076341dae2c383b1a0ed7317639babddd014483b1a0ed716141d89076c98bb0589076341dae2c483b1a0ed7317639ba8289076341dae8c483b1a0ed731760b120ec683b5c589076341dae62ec73757bba007fffdcc083ffee4161c1d8b076c8b0e0ec583b64c5d82c383b1a0ed71a1c1d8b076c98bb1cdd02c983b160ed9164c1d8b076c98bb06930762c1db234983b160ed9317639ba3ddcc5c683b0e0ed1161c1d8d076b98bb0587076341dae2c383b1a0ed7317639ba0b8d0762c1da22c883b1a0ed731760b220ec683b5c591076341dae62ec73747bb9807fffdc8083ffee216141d8b076c8d0a0ec583b6cc5d82cd83b1a0ed7166c1d8d076b98bb1cdd434283b120edb1a141d89076d98bb059b076341dae2cd83b1a0ed7317639babddd02c283b1e0ed91a141d8b076d98bb059b076341dae2cd83b1a0ed7317639ba86850762c1db634283b160edb31760b360ec683b5c59b076341dae62ec73757bba007fffdc85c683b160ed1167c1d8b076c98bb0697076441db62cb83b1a0edd317639ba0b8d0762c1da22c883b1a0ed73176191a0ec583b44591076341dae62ec73747bb9007fffdc40c7ffee0 (by decide +kernel)
private theorem k50 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨285279236,8830991859712,76861657838801266⟩,⟨5242960,2748821012480,23090096856332⟩,⟨282880,148310589440,74445817556⟩⟩ := by
  apply branchImp _ 30 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k51
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k52
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k48 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨16843780,8830991728640,282596035809650⟩,⟨5242960,2748821012480,23090096856332⟩,⟨282880,148310589440,74445817556⟩⟩ := by
  apply branchImp _ 28 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k49
  · exact fun _ => k50
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k46 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨16843780,8830991728640,282596035809650⟩,⟨5242960,2748821012480,23090096856332⟩,⟨20736,148176371712,357630164⟩⟩ := by
  apply branchImp _ 18 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k47
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k48
private theorem k44 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨16843780,8830991728640,282596035809650⟩,⟨1048656,2748812623872,1099595601164⟩,⟨20736,148176371712,357630164⟩⟩ := by
  apply branchImp _ 22 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k45
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k46
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k42 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨20736,148176371712,357630164⟩⟩ := by
  apply branchImp _ 24 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k43
  · exact fun _ => k44
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k40 : Impossible ⟨⟨67108874,21990233079808,4503600340410452⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 14 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k41
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k42
private theorem k53 : Impossible ⟨⟨10,21990232555520,84⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨67113216,146029412352,4503891703324752⟩⟩ := detected 35 70368675949216 _ 0xa4c5850e1dcd (by decide +kernel)
private theorem k39 : Impossible ⟨⟨10,21990232555520,84⟩,⟨66564,8830989631488,4363407730⟩,⟨1048656,2748812623872,1099595601164⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 26 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k40
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k53
private theorem k37 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1028,8830452760576,1052978⟩,⟨1048656,2748812623872,1099595601164⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k38
  · exact fun _ => k39
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k35 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨4352,146028888064,17891408⟩⟩ := by
  apply branchImp _ 20 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k36
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k37
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k33 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k34
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k35
private theorem k31 : Impossible ⟨⟨10,21990232555520,84⟩,⟨1028,8830452760576,1052978⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k32
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k33
private theorem k57 : Impossible ⟨⟨1048618,23089777737728,1099556357460⟩,⟨260,8933531975680,66642⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := detected 37 70368743127680 _ 0x185b2cb61ecb40c41fd3484c39be35783daa356900d07eda25a4d423cd1268e1ed77d6c8c48ca481dbe85083b5cc937752c7165d40c61fdf0e7439aa96bbc9128144f8eb4c0427fd901c0ecb300ecc1c303bc28530b07699d076d9f31c4a39b166b8746489a387b30583f8535a20255fecf (by decide +kernel)
private theorem k58 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨1048836,8933565530112,1099784590418⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := detected 37 70368743127680 _ 0x24483b2cb83b120edb42241d9f076b98bb03a48d07e2c1db21d24683f160ed9397641ba069d0762c1db234e83b160ed931760d3a0ec583b6469d0762c1db262ec73747bb9898d0764c1daa34983b160ed931760d260ec583b646930762c1db262ec73740d160ed31ff30093ffb603a48d07e5c1db21d24683f2e0ed939740d320ecb83b7c6990765c1dbe62e873731f1a0ec983b546930765c1db262e81a2c1da63fe6a36c00ddffb905a48d07e5c1db22d24683f2e0ed939740d320ecb83b7c6990765c1dbe62e873731f1a0ec983b546930765c1db262e81a2c1da63fe6a36c00ddffb803a312743997076c973a0ec783b8cc5d074783b160ed33a3c1d8b076998ba1cdb0020bfede1a5c1d9b076e8d120ecc83b5cc5d834c83b2e0edf1a641d97076f98bb1cdcc6c683b260ed11a641d97076f98b99cdc84534b83b360edd397009512e0ecd83b74e5bc2cb83b2a0edd316c0128ffb88b8907668fb4848d076341da624683b120ed7317409120ec683b7c789076341dbe62e8737019120ecf1fef1b1a0ec483b44d8d076241da262e836341d8907689b1a0ec483b44c5d0e6e026341d9e3fde0127ff670f1a0ed51ff50f1a0ed53e341daa3eea3e3c1d8d076a98f6247c81cf8f076341daa71ec12a296841d893e1cdd48e901f1ffb687952a0fdc26a43459969ad0129681884b42f8bf843b107b5c5ae20580ea03bba7adb20b8381fb4929a967ec58b0772a4873e1cd90e0ed35e6880b6ffb5868b076987531a2dd60e2d346a587b4cd9a45d89003f58c83b70b0b0e66970767bb32aacb8541da22cd99202abfecc (by decide +kernel)
private theorem k60 : Impossible ⟨⟨65578,23090281054208,4297764180⟩,⟨260,8933531975680,66642⟩,⟨1048656,2748812623872,1099595601164⟩,⟨1024,34359738368,1048608⟩⟩ := detected 36 70368743062144 _ 0x98b076693260ecd1f6d07160ecd1f690716341daa4dea26be3c1d8d076a8d160ed31ff334b803a68707698d0e0ed31ff30907ee207667131a0ed90e0ecf1644483b3d70b9bc2c783b1a0ed516ae1c987334bbb4e1cef7f40b47222c1d9a3c5873989930766931a1dd23e6d0f4b1a4c3bcc5dea0e54a83f2ca9307658ff587951a0ecb26670d160ed31ff35eb80d8b0763c1da263e801ebffe6071a0ecb1a0ed5163c1daa3eea125ce8d07698d160ed31ff32eb8078d076a8f550f751ff585a3911254399a6bda12a24c68771c4870769a65c2e67072a1c1f9a4ddaa46601107ff0e241d961c1d9a2c383b347fc41c583b347fb45d2c383b24483b0e0ecf51e6092a2c9873447a4a58bb1d579c02bfffd8 (by decide +kernel)
private theorem k62 : Impossible ⟨⟨67108906,23089744707584,4503602489992532⟩,⟨260,8933531975680,66642⟩,⟨1048656,2748812623872,1099595601164⟩,⟨66560,34896609280,4363125088⟩⟩ := detected 35 70368675953280 _ 0x48b076b0707731153180fd86c2f750d184c57ce251c3dba31244a887b646a6402ae555ef89162c1d9c1d45345f9e2cb0c156cba3128e1c1fa69a5ed5 (by decide +kernel)
private theorem k63 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨67109124,8933532499968,4503617092789330⟩,⟨1048656,2748812623872,1099595601164⟩,⟨66560,34896609280,4363125088⟩⟩ := detected 35 70368675953280 _ 0x1ca8b0761c1da61ca8b0761c1da670ec461c1d89076ba3160ec383b4cc5d8e6e82a3c1d870769951e0ec383b4cc5d874783b0e0ed33a3c1d87076998bb1cdd1eede3a2c1d8707699d160ec383b4cc5d874783b0e0ed33a3c1d87076998bb1cdbdeee0223439a42c883b2a0ed716441d95076b98ba0593076441db22c983b220ed9317439b78591076541dae2ca83b260edb316f39b8005effdc45c383b347d9c54883b120ecb42441d89076b98b3848b07698ff98a93076241d9663ec2a441d930765a1220ec483b5cc59ce6e442441d8f076b98b78e970762c1da662d242441d95076ba1220ec783b5cc5bce7e816541d93076d98b804932a0fd126f101757fb5898d0764c1daa34983b160ed931760d260ec583b646930762c1db262ec7374131a0ec983b546930762c1db262ec1a4c1d8b076c8d260ec583b64c5d8e6e8f7720d160ed31ff3131a0ec983b5498d0764c1daa62ec1a4c1d8b076c8d260ec583b64c5d8e6e81a2c1da63fe60127ff701d1e0ec583b4ce8f0762c1da662e8736f21220eca83b5d091076541dae62e8737117120ecd1f6923260ec583b64d9307688ff88e970762c1da662d236541d87261cd138f476358e990767ca8734ce39c0bebfedc122c1d870769a10e0ec483b5cc5d024583b0e0ed3421c1d89076b98ba1cdc83c783b0e0ed31e3c1d87076998ba078f0761c1da63c783b0e0ed3317439b93ddbc2c383b120ed7161c1d89076b98ba0a8f0761c1da62c983b1e0ed7317439b7bddac94383b120ed74a1c1d89076b98ba12930763c1dae94983b1e0ed7317439b7bdfd85c383b4c7fcc25443da474b83b220ed322541d93076d98ba0e8f076441da644a83b1e0edb317439b7bddc48c883b260ed52e1c1da63fe612a21ed2425c1d91076998b8b0dc05584c970e6541da680dc22ba1c1da61d4c3fcc8ece06e4ff6607120ecb0e0ecd1296345b9cbdd8 (by decide +kernel)
private theorem k61 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨260,8933531975680,66642⟩,⟨1048656,2748812623872,1099595601164⟩,⟨66560,34896609280,4363125088⟩⟩ := by
  apply branchImp _ 26 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k62
  · exact fun _ => k63
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k59 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨260,8933531975680,66642⟩,⟨1048656,2748812623872,1099595601164⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k60
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k61
private theorem k56 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨260,8933531975680,66642⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 20 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k57
  · exact fun _ => k58
  · exact fun _ => k59
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k65 : Impossible ⟨⟨65578,23090281054208,4297764180⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨1280,171798691840,1376308⟩⟩ := detected 37 70368744110720 _ 0x162c0ed91c81483f9274483b64a93441dd745639d32481dae1c603b747dc4641da6dcd11c6d60d970ee6995e186439925dc7746794240ed724ae1ecf34b8581db24ed377e1cb1c34643ba238e1a4926c058d53e8e4c599b30cb (by decide +kernel)
private theorem k67 : Impossible ⟨⟨262186,23089878401024,68730660692⟩,⟨65540,8796629893120,4295246098⟩,⟨80,2748779069440,5388⟩,⟨1280,171798691840,1376308⟩⟩ := detected 36 70368743848576 _ 0xf2c892e1cd1360ed518a28e4c798740a62d643dae1d4c3d9eaccd (by decide +kernel)
private theorem k69 : Impossible ⟨⟨16426,23091891666944,269135828⟩,⟨65540,8796629893120,4295246098⟩,⟨262224,2748913287168,68740470540⟩,⟨1280,171798691840,1376308⟩⟩ := detected 35 70368743832192 _ 0x1a5459707688f220ed3164cc9 (by decide +kernel)
private theorem k71 : Impossible ⟨⟨16777258,23089746280448,281475692369236⟩,⟨65540,8796629893120,4295246098⟩,⟨262224,2748913287168,68740470540⟩,⟨17664,173946175488,290783476⟩⟩ := detected 34 70368727054976 _ 0x164c1d87076b8d260ec383b5cc5d82c983b2a0ed7165c1d87076998bb1cdd02c983b547fd45c383b4c7fcc2c983b2a0ed7164c1d95076b98bb0593076a8ffa8b8707698ff9b4dc034983b0e0ed71a4c1d87076b98bb0693076a8ffa86870764c1daa34883b260ed5317639ba068707698ff986870764c1daa34883b260ed531760d0e0ed31ff351b80082ffdb444983b2e0ed93a4c1daa3fea3a441d93076a98ba0b9107698ff988930765c1db25c883b4c7fccc2e00145ff7121260ecb83b648aa892e1dd32ef33837058f0764c1daa34783b260ed5316d1d1e0ec983b54c5d03c883b4c7fcc3c983b2e0ed93a4c1daa3fea1e441da63fe691f0151e0ed11ff117160ec783b44b8b0763c1da262e01a3c1d93076a8f2e0ec683b74c5c0e6da2e441da63fe61e4c1d97076c8f220ed31ff330ba00667fdb83c983b2e0ed91e4c1d97076c98b90b93076a8ffa8b8f0763c1daa24783b220ed3317239fa0b8f0763c1daa24783b220ed3317239b8048f076441da624783b220ed3317239b70c8f07688ff88097fffd80be3fed41296641d93076a99160ece83b44c5c024f91076541dae70dcc46b17160ec983b44c8b0763c1da262e81e441da63fe61e2c1d8f0768892e0ed51ff50f220ed31ff348f8048f0765c1daa24783b2e0ed5317009220ec883b5cc5d05c883b4c7fcdcadc123c1d97076a97220ecf1fef091e0ecb83b54c5b824883b320ed7317009220ec883b5cc5d034883b4c7fcc02affeda123c1d8f076a891e0ec783b54c5b43c883b4c7fcc64983b447fc464583b260ed11a4c1d97076c98b6879107698ff9a8dc824783b1e0ed51a441da63fe6324c1da23fe2123c1d97076a8d220ed31ff330b90b8d07678ff7804cfffb824783b1e0ed5324c1da23fe2123c1d95076998b928dc0071fffec164c1d99076b8b2e0eca83b4cc5d82c983b320ed7165c1d95076998bb1cdd02cb83b547fd41ca9707e9937985990765c1daa5ca83b4c7fccc2e00e441daa5c1fa62cc83b2e0ed531733cb70491076a9707e98d260ecd83b64c5ccf2da02e4ffea0f51260fc895076d8fb2d45ac1595ffcc (by decide +kernel)
private theorem k72 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨16842756,8796631990272,282578854891794⟩,⟨262224,2748913287168,68740470540⟩,⟨17664,173946175488,290783476⟩⟩ := detected 34 70368727054976 _ 0x121c1d97076a99160ed11ff109320ecb83b54c5b84c783b120ee1316f091e0ecb83b54c8b07688ff8848f0765c1daa63e82e2c1d9e3fded36a091e0ec783b5448f0763c1daa62e82e2c1d9e3fde2e4c1da23fe2d3f2092e241faa3c983b547fd4acec1a441d8b2a1cd7386d0b0e1ccc (by decide +kernel)
private theorem k70 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨65540,8796629893120,4295246098⟩,⟨262224,2748913287168,68740470540⟩,⟨17664,173946175488,290783476⟩⟩ := by
  apply branchImp _ 24 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k71
  · exact fun _ => k72
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k68 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨65540,8796629893120,4295246098⟩,⟨262224,2748913287168,68740470540⟩,⟨1280,171798691840,1376308⟩⟩ := by
  apply branchImp _ 14 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k69
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k70
private theorem k66 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨65540,8796629893120,4295246098⟩,⟨80,2748779069440,5388⟩,⟨1280,171798691840,1376308⟩⟩ := by
  apply branchImp _ 18 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k67
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k68
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k73 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨4,8796093022208,18⟩,⟨65616,2749315940352,4300215564⟩,⟨1280,171798691840,1376308⟩⟩ := detected 37 70368744110720 _ 0x9120ec683b3c58f076241daa62d8163c1d89076a98f38589076a8b1e0ed51f7527f8048d07624a8734cb89076241d9e63e0123c1d8b076a891e0ec783b54c5c0e6d8fee60b1a0ec483b4c48d07678ff78489076441d9e62dc2a241d9a3fda2e241d8d076798b9048b07688ff883a887b307300b262c1faa3c983b547fd4acd801dbff760b1a0ec683b4c4912e0fcf26ef0b221ccc2e2c1d89261cd13870687a060b55122cd8af18965c1da64ed16ee909120ec383b34b8907678ff7838b0e670e30a255243d966cccc7eb0b5e120fdf266ce83b449bae3558603f24f0b0e69a33162c1dba2c583b247daa596c3db2253984a8f346799e02bdfed4 (by decide +kernel)
private theorem k64 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨1280,171798691840,1376308⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k65
  · exact fun _ => k66
  · exact fun _ => k73
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k55 : Impossible ⟨⟨42,23089744183296,1364⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k56
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k64
private theorem k75 : Impossible ⟨⟨138,22265110462464,17748⟩,⟨36,9895604649984,1178⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176384 _ 0x5a6894b0f718b4d120fe52e5cd912a87459be641d8b54267c39b44c1dae8cd512acba241db2be2c583b34b93345b998352c4a787b64683f74627a98907e917f5a1f895536341d8b2a1cd31a4c1dae3fdc162c1da6b24fd412a62c1fae4fd2e7ec0f16341d99221cd3124c1db23fd422441d9a3fd29f62459b1e9a1ed31e0fd416a85078734cb9982cc950767a90f07e4a33438d9c397070c0eec9c620f6f8e5c59176a894f186c77ae70d83b30d16361cdd4674a83f6c9b922c1da728cd1e34a83b6448907668ff70593076c8fb58e2e8b07699c076c95261ccf5e667af16441daa3ce93156d1a261cd034707981e0fc91a76cc36441d9a2cdaf8b7687ab9f261ccd2e68135a0fec52f38059bffa807a1fec8 (by decide +kernel)
private theorem k76 : Impossible ⟨⟨10,21990232555520,84⟩,⟨36,9895604649984,1178⟩,⟨208,3023656976384,32014⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176384 _ 0x1c2e0ec9200eed175f1c743ba85cc8280ecf26816d788932e0edc1fe7aab407282d08530f6b1bf2491e1e64795156a1657100fda276c39f2c419268439bc7c583b445a04e5c8202e2ad95b4a6c083840f095a0f6b975c222dcb6367008dfff1c5c983f7c4100eee8f076c945922383bb85dda1c78f83f6472a87b4c403b5caab9107ea13f906b009efff304299e261dcb2a2c3bac3ca8b076fae17368a8b076fae0842ac2dda16b4544aa12b42119c24415076d2107680820aa2dcb2c2d083b50f8b0768a2f62ed9825616c88e361dd412653c7a617166a9eb340fd6229c38c8736062c95166b19530f693af20824aa1d07eb11323d487598bacb0191ffe0733fecd (by decide +kernel)
private theorem k77 : Impossible ⟨⟨10,21990232555520,84⟩,⟨36,9895604649984,1178⟩,⟨80,2748779069440,5388⟩,⟨1152,309237645312,1196072⟩⟩ := detected 38 70368744176384 _ 0x6951e6439aca82134cae0f72cb23459a03568a161d6994592c0fdc1650399e2c1d9a2ca1907e78d2669c9a366165c4b30b41ed7209054599a4c69c2c252d4c5d9e88d1b3620403b54d03b64e2987b3c68953183cca58b32113a42068f076b891e1ccc2a40583f34b96f460da80281ffce (by decide +kernel)
private theorem k74 : Impossible ⟨⟨10,21990232555520,84⟩,⟨36,9895604649984,1178⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k75
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k76
  · exact fun _ => k77
private theorem k78 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨112,3848290697216,7950⟩,⟨1024,34359738368,1048608⟩⟩ := detected 39 70368744176512 _ 0x40a03b548155816e68e260ed51f630d1c15eb114c180fdd3470b0ab1aa0401db84fd57fe4102e0ed63a59756c88f318301db064a905c166726f52b58e2155306972eb01fd645630d0c07679d076f0d4c0f698d5c18643bb644d7ab48d21a5d7c683f1c79f51631e6a1b076a8d520fe40f535c2a8e441da4a88dd838be5490f07e41ab383a8ae2999260ecd1f6c074d0fea0f511c7090e514717e42675b3398041ffecb343c1da01c1daa681dae64e83b7c9113e1dcd2698cb223c1db054391574f1eea2af162c1dc64c1db2a23d2c983b6c9fb41d703990eed9265280ed9265cd16d687af58987610e0fd82c71418490f3388213a2bcd2e64d03b6c92c87b44983b555f96451cb83b646990e0ecf26672f75005a3fd983d34583b5ca930767a693b386a58b076b13f309aa971a1cd01a5c98af2c5ad97510f6797f5251a40279ffc804f8ff63d20803b3460807670850160fd5276b88160ed1220edf18681daaacd3165c1db430b87360a881a2acf16341db01c397362ada4ce860f50b160765992c1dcc1a0ed80e40baa8c2a501dae3fcd54678f0e0ede4810be8e2ecb1a0ecc107039a1c6aca34c0583fd901e0ee74c1c0fcb323c783b2c69375c603f604130766100766881e201faa64b5aeeaca2587f5804d7ffa40911ffc9 (by decide +kernel)
private theorem k54 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k55
  · exact fun _ => k74
  · exact fun _ => k78
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k26 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k27
  · exact fun _ => k31
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k54
private theorem k81 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨36,9895604649984,1178⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744177280 _ 0x18a86d803db46c1fba38a1a1a38d22465003b3862d0e363bd39ac6cf03b34b03b4ca248907e70f466498e5a0feb1e746af942870e07eb1607ea093024c0732889a7320d8c220ed93824e18157014365cc8e312acaa2ed21a481daa681da26ecee3680c5d4f180eda24b47870eb589943478a03f5871db346aa0d0765121c48c8ab59539238b0f3458399429583da835383f98e8d00193ff658955120fd21a241daa3ed4226c48d15650a12ac29483d964968c0b735759c58983b48fa59a16ea0e28381f964cc922b4241fa429583d968ecdd566182e6c603b50b83b58703b48883f2d01b076e15265acd1a58b03f389993d5c6250d34b81ed912241d9e2d54b9a43d54a83f48511300ecf2665af33b91a00785ffc7 (by decide +kernel)
private theorem k82 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨4,8796093022208,18⟩,⟨48,3298534883328,1798⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744177280 _ 0x72cab0e2c1dcb1c0ed10e641dac96581da87ecc16b62c1db23c603f507140e638d161c1dac4dd29c650e604b4f2c0fd20ea65459a83935492c7d941c783b58a8a240ecd224c583f48516b520d980245fec38d1a0ed51a683ba239543f9e4460d221ccf2d650a4b2c3058775c5268f16672e7480443fda03d7869e0eec141a0fce1a403b9440ba8ac0f730a21fd62aac341fa83d59605d9c64903b55409f950fcc1aa46060d4e0f6b0c180ed6244cca1a60603f596452c0f16672ab4052f279507e88d07e923f2c04cbff8e0541fec9 (by decide +kernel)
private theorem k83 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨96,1649267441664,7178⟩⟩ := detected 39 70368744177280 _ 0x1a98341dae92341db26478915690d1260b1554342cd03092a82ecc6be50914ac45603d9e2574fab8f730797076515241dd8140ecd565e79cce269a54607314481d9e389ba82940b03b48717726798e5935a078d076c935a2c0fd2145cd41e301dc048b16f4062d114d0eb41ed2564661c88f07e69007e6290a4de70e144c783f58aad0f07e993b488b195500e301da6389230e6531b3765920499fecb (by decide +kernel)
private theorem k80 : Impossible ⟨⟨266,22127671508992,68340⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k81
  · exact fun _ => k82
  · exact fun _ => k83
private theorem k85 : Impossible ⟨⟨65546,21990769426432,4295663956⟩,⟨260,8933531975680,66642⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744111776 _ 0x514701dbe297c3d9e14b1a1838d75b2e8a281faa15555d807d8e3d7b962570483f1c28a0e65850e5130758a161455b01d28383b6d88bfaba8d13254e8b076715455717e5054e2e0fca27e3855c140fd516ba1fd7284460af1db7850a0ed7166839947dc90aaaba8e5d44b99e0327ffd318ae3c1fa83902d92571e639f5c283875946c283b5c50c581e2dc74de5925b16503bb26cba60b1d67971630578e4d54283b3cc92540f6ba732b858c2414d8734c98a0e0fcb2667854a57176d467242b40e07ef8e07e385076617281dca3a0fd31e1451c15e4ddb440cfbfd8559120eca126c603f1499962964283b249da2711c603b58a03b243a5aa0bf159daa5c8910769995b0fea1b1c1dc50e24483f28503b15789a6f2f0d9e03c5fecd (by decide +kernel)
private theorem k86 : Impossible ⟨⟨10,21990232555520,84⟩,⟨260,8933531975680,66642⟩,⟨65552,2199560126464,4296020228⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744111776 _ 0x50e0ec383b2c2870761c1d9662e00a1c1d9e3fde0e2c1d8907688f120ed51ff511160ec383b3cc5c946d20a1c1d9e3eec0a1c1d870765850e0ecf1fef05160ec383b3cc5b02c383b3c28707678fb793dd80207ffe61e2c1d8b07668b0e0ed11ff1071a0ec783b44c7b01488707658d0e0ed31f6b0b0e0ed11ff1437983910e0ec583b5ce1c00307ffdc0e341d8507688f1a0ed51ff5070e0ed11ff1070e0ec283b44787076a8ffa985b81c683b2c7fac14383b0e0ecb0a1c1d87076598ba9cda41c683b0a0ed10e341d8f076898b9838d0763c1da262eab5f005160ecf222c1d9e3ed24fef071a0ecb0a1c1d963ed65e57722c0e2ca83b1e0ed1386c01cafffa03a487076987120ecd1f73290716141da22c38773517b96bda0a141d9634383b4c7dac24383b4c7fc414283b120ecb317305120ecb0a141d963ed64f70091e241d9a3c283b347fb4ace8123c39b84899a0766a5870762c1d92b1d82aa42c1db4141d9a252c28b31d9b9c050ffeca0eae881f96802b09316e1c78777c3924d166a99455b490a9a1ec7261c7aaaf8f07e59b35e378f0a141fa64cd11e141db6341daa34985161cd72de154c3da23c58d0761498f1568a333b999404b7fed42238e0b07678f076a18530f650a282c578a2c583b50a03f4c2ad9107e593b29bd8e1d80a99076891140ed51fe78a07e2bb33428a2a44ca507f482930e6a124a280fdc240ed34d476597269c4ca07728591160ed726e39d4b0e5ca03b44d59b64cf0176ffe68f150769851cae1ecd3a4c283b549b9e356cc83f509f94296068b71caa7201c0fd80a0edd0a3839a454d03b282960ee39a2c1ccd5de8e9f2c071ffd920a17fecc (by decide +kernel)
private theorem k88 : Impossible ⟨⟨1034,22024592293888,1059572⟩,⟨260,8933531975680,66642⟩,⟨16,2199023255552,260⟩,⟨65600,550292684800,4299166984⟩⟩ := detected 38 70368744110752 _ 0xe9e9aac59311c5da230c871eac1ed435e48f3638603f1c44a0af60496541666a3be314791076a97491845245bac64683b253c9d8f1ac299284c90f0e638d1a0ed20e4dd6343c1d9c39683d98381da61d7993c2cb (by decide +kernel)
private theorem k90 : Impossible ⟨⟨4194314,21990240944128,17592230611028⟩,⟨260,8933531975680,66642⟩,⟨1040,2233382993920,1065316⟩,⟨65600,550292684800,4299166984⟩⟩ := detected 37 70368739916448 _ 0xc1c0ed35b18ce1ca0ef5c5ac93120fc7186ac5adac8bf3c7278d07e98f1e0ed11fedabb144a2a88749262dd93e674283b5c60e0abaa22fcd1244703b1c99a718d5 (by decide +kernel)
private theorem k91 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4194564,8933540364288,17593277697106⟩,⟨1040,2233382993920,1065316⟩,⟨65600,550292684800,4299166984⟩⟩ := detected 37 70368739916448 _ 0x14483b2e0ed50a241d97076a98b80c8907698ff98c89076541da664483b2a0ed3317039bb02890764c1daa14483b260ed5317605120ec983b542890764c1daa62ec737019220ed31ff30093ffb3049107678fb482890765c1daa14483b2e0ed5317019120ec883b4cc7d824883b3c7da414483b260ed50a441d93076a98b48a9107698ff98a97076441da662ece56600edffb70291076341daa14883b1a0ed5317005220ec683b54c7d84574a83f220ed30a441d8d076a98bb1ed980283feda0e5d2c683b44bbc414883b1a0ed50a441d8d076a98b708ae9507e441da673da0a922c1d9e4ecc1a961fe20115ffec170e0ec983b44887076441dae62dc22341d91076b98b68c9107698ff98893076441dae62ec124c1daa3fea2e541da23fe212441d9e3ed212441d9e3fd80a241d93076a85120ec683b54c5b414483b260ed5317617220ed31ff309220ecf1f69091e1de2580a441d93076a855b0a0ed127f134b7006dbfd9844483b0a0ed712341daa3fea1a441da63fe636341da23fe212441d9e3ed2122c883b3c999835550970ee4c1da244983b547fd4e0dc01a9fff002c47fba0baa932e1dc983b4501bc4d50483f34a8f0e68a28d128a341da83cd59728ce (by decide +kernel)
private theorem k92 : Impossible ⟨⟨10,21990232555520,84⟩,⟨260,8933531975680,66642⟩,⟨4195344,2233391382528,17596549454180⟩,⟨65600,550292684800,4299166984⟩⟩ := detected 37 70368739916448 _ 0x34883b120ed30a441d89076a98b9068f076241da634783b120ed3317239b78291076241daa34783b1a0ed3316f39b70291076341daa34783b1a0ed3316f0d2e0ec683b4c68f076341da662de736e7bb484ab8d07e341da634783b1a0ed3316f05220ec683b5468f076341da662de73ee09571a0fc683b4c68f076341da662de7b6c00c5fffb0887076241dae5c383b1e0ed1316f110e0ec483b5ca8f076441da662de736c15220ed31ff3152e0ec883b4ca8f076441da662de121c1da614383b4c7dcc9ed2d37605220ec483b54791076241daa62de73ee0147fff68b8f07688ff887910761c1daa34783b120ed3316d090e0ec783b4468f076341da662da7369151e0ed11ff1090e0ec783b4468f076341da662da46241d87076998b48a8f07688ff8b97c83c883b260ed52a3c1da23fe2616e211e0ec383b4d08f0761c1da662e41a3c1d8d07698d1e0ec683b4cc5c8e6da3ed61c1da684483b4c7dccaed2015fffec172a0ec783b44c7d808a3fee8163c1da23d443dc47ece2aae151877220ed31a241da28a341d967ece907007160ecd623824483b2db09da41d74687221dcb356d567504890763a2850a0ec91f688957541e0ed2506de236a8341da44fd81c14483b446890ee905420edf1fea3ab8039c2639683d9e1490732551960383fecc (by decide +kernel)
private theorem k89 : Impossible ⟨⟨10,21990232555520,84⟩,⟨260,8933531975680,66642⟩,⟨1040,2233382993920,1065316⟩,⟨65600,550292684800,4299166984⟩⟩ := by
  apply branchImp _ 22 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k90
  · exact fun _ => k91
  · exact fun _ => k92
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k87 : Impossible ⟨⟨10,21990232555520,84⟩,⟨260,8933531975680,66642⟩,⟨16,2199023255552,260⟩,⟨65600,550292684800,4299166984⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k88
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k89
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k84 : Impossible ⟨⟨10,21990232555520,84⟩,⟨260,8933531975680,66642⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k85
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k86
  · exact fun _ => k87
private theorem k94 : Impossible ⟨⟨4106,21998822490112,16820820⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨320,687194767360,86044⟩⟩ := detected 39 70368744173216 _ 0x40a03b5cb950e6894241dca22ac441db841783da68ece14aaa6294498b738fb8e3cc0b07ed0b07e71457240ed3145cc77de28a280edb269c40a8a15e28a5e4e265c39a86dc7261c283f38b0707688ff695b9628aa29207699733c0507fd9a5c383b38503f843ab07f483ab07f90b03b4c5aa14076b13b543a58a076ea905076a104e68921cb8509073447289316e69620481daa141da2401da6adcbc3e780fd7ff141498d0767921a0ed61f6b930a0ed8224cd01e9a3c1da24ece14a44498f24e287900769a70f550f62a731c6b12c1052282cd31e35643d8a5d41645f944c515076b90076792570f62af3391c0413fd9604fffec9 (by decide +kernel)
private theorem k96 : Impossible ⟨⟨16394,21992380039168,268609748⟩,⟨4100,8804682956800,16794706⟩,⟨16,2199023255552,260⟩,⟨320,687194767360,86044⟩⟩ := detected 38 70368744156832 _ 0x1d483940ee81207f014524517698928ac15243faa6dcf2e553cc03f151cdb9a40483b8cc17204848ab144a812490f6517b4e4da25caa526a28d240ec51f6491505e26141d9a6ccf47a564c483b5cb090e651826a01498775cbb851e1cd1248a5d3c483b4cd98e1d495d247d9a0229fecb (by decide +kernel)
private theorem k97 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4100,8804682956800,16794706⟩,⟨16400,2201170739200,268699012⟩,⟨320,687194767360,86044⟩⟩ := detected 38 70368744156832 _ 0x1c683b1e0ed10e341d8f076898bb038d0763c1da21c683b1e0ed1317639ba048d076441da634683b220ed3317439fa83930a7c399a5bda1a341d8707698b260ed51f6b054a3c1d9a4dda0e341d93076898fb369b81584d83f220ed33972050a0ecf3a0fc683b4d25c01498d0a243b9e69de0a1ca8d0e6896f8898f07668d2e0ed51f6d0d1a0ec883b4cc7d834b83b54691076a8fba898f07668ff69ffb834683b220ed331720d1e0ec683b4cc5c01c683b3c7fbc1c683b447fc444283b3479107668fb68893076a8ffa869107698ff9838d0763c1da262dcf1740183ffb607a88707e6870a0ecd1fed0d2e0ed51ff50b2a1cd61a3c1d8d076987260ed11ff1071a0ec983b44c7c147e81a4c683f5438507668fba959d83498d07ea8d220ed51f750b45260fcd27ed4777078d07698b261ce61a3c1d8d076998f58a83f785930ef60b261ddc363c1d8d076989260ed11ff1071a241f9e4dde98f43000c3ffb901023fda824a83b0a0ed112541d85076898b7048d076141da224683b0a0ed1316e39b6848d076141da224683b0a0ed1316e092e0ed51ff551f804a1076141da224a83b0a0ed1316e39fb04a1076141da224a83b0a0ed1316e39f6078707658759262cd5164c883f549bd4fad6164c3bcc24a83b0a0ed112341d85076898b6848507698ff9848d076141da224b83b547fd424283b4c7fcd23e00e965c1daa44983b547fd4aed632141d85650f699cfb007dfffd0155ca83b0a4c39a280de05c9ffe80b4d446839aa2c1fa24d2d3c883f34bd8a355498b71aae6c1fa0b296153c88b71d7992022dfed2263c88b520f6492161ccd0aa03c1da424b98f26ca (by decide +kernel)
private theorem k95 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4100,8804682956800,16794706⟩,⟨16,2199023255552,260⟩,⟨320,687194767360,86044⟩⟩ := by
  apply branchImp _ 14 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k96
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k97
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k98 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨4112,2207613190144,16843076⟩,⟨320,687194767360,86044⟩⟩ := detected 39 70368744173216 _ 0x17514f2e0eda2eb8a29e3ece1e0fc5148a441faa141fae7ec71c2c2870e6b8a470f6c8712381fa43d7838b36135aa1c1da386d30e501d92892438b7607a59b16eb854e4b0e0fd82f6c874b0e0fdb0e0ed938601db63ecf141c39a71cd1014cff62cc83b2580914634b2e3cda0aaa5c283f2cb99c28ab02985121cd73d664b8a221cd34b35e3870a681d94898128d0f74d6050e6725be33c06dffd9a254cf8707e28559491761ccaeab8f3348a385076a87321cc4aeab8bb35a1b024387328383f68a32054b0f6f09076d2507ed856034716ca9634c50557551ee14a870764854d0f68a333c0473fda449542a00e67972a1dcd1ea4154c79a24cb8907668507e79f31488503b70b03f44383b15249132a0ec92a94922fc54ee6deb2c064ffd9c0841ffd0 (by decide +kernel)
private theorem k93 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨320,687194767360,86044⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k94
  · exact fun _ => k95
  · exact fun _ => k98
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k79 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k80
  · exact fun _ => k84
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k93
private theorem k0 : Impossible ⟨⟨10,21990232555520,84⟩,⟨4,8796093022208,18⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k1
  · exact fun _ => k26
  · exact fun _ => k79
private theorem k101 : Impossible ⟨⟨1042,19825569038336,1067884⟩,⟨12,13194139533312,114⟩,⟨96,1649267441664,7178⟩,⟨0,0,0⟩⟩ := detected 39 70368744176512 _ 0x3d68cae87b80b83f30ead0c590f6797b48c2f20261de2344960e83f3cb9b2dbc92faaad105f0fec914c503a0edb2f6e3ff5899c380ed13a441db03fc8383c911076d10401dd74c63d403fac3cea3361ccd260fc8220fd65d66009dffb388ac1624b81fc3ab8d07ed13b406ad2c8f530f681bb303ab292e185a0f6c9ff386185c1ca01ed1320ed22caad40166ffe1c7a634441dc0217d685f9c5039e200ed3104039b01c1dacbac7a71f07ea1c076e8f50340fce3a5dc7104d7059a54bd70e701dbeb2c6481db0381db648d03b6d78883b38ff9048d8d1c38d01c741dbc609143c4c579aa6d60140ff6601717fb24caab018076d902abe781db45dc8160772122eac845ba89bdc18617178d9a076b1ef2541d07679883fb8701dae741da2408a53838cf22c05079c0e6d1af30e170ee4fdb34daf8f1e981ed112b89a6c7ba05d686070e69072e1dc94d6b61f207ab070768901a0ecc3a4cdc20a25c90eb52319c0723fecb (by decide +kernel)
private theorem k102 : Impossible ⟨⟨1042,19825569038336,1067884⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176512 _ 0x405ac87590fe68d101ddc1aac44587340b9a62d2134403f317039a201c399834d3a4f9cb0d0765a0181dda1690b03b554cf1ab743ab0707f0075b56176b912c1cd26e6a0081fff3c4301420ac1fd322401d8cb689160e661018a16c603f44b0d220ed25be59a200ed7203cd081c6888200ecb160ed337664a31c0643fd924180d83b305890e6909560f6689560f639218481d96412d6c68f35cb8c0e6ddd11e401dbe412c3db46140803f6c9db8256458b334b8d07689d3840c8ab3d3399f7d40eb43488733c6a7ae262b13f64fa616201d3078b7251196256cd83f1d44a9024921c615b2dada8026ffec80369ffe48a03b8068907638fb603a4a68bb2040d471aa41fdb36eb0f3450e83f34b5969cc83b1ca9a282bd71634a8b076495076822b466f980351fece (by decide +kernel)
private theorem k100 : Impossible ⟨⟨1042,19825569038336,1067884⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k101
  · exact fun _ => k102
private theorem k104 : Impossible ⟨⟨18,19791209299968,300⟩,⟨1036,13228499271680,1061362⟩,⟨288,1236950581248,74776⟩,⟨0,0,0⟩⟩ := detected 39 70368744176320 _ 0x49e340fe2320ecd03f8081c360ecf1c07700ff69419649011076c133385a71107713199221ccf44701dba3fd022a490803f84b98f341de0d6e39d4e5c1e0ed92f62ce03b7c583f80b21382ad31cd06c1dc454b9b138d416c6381db86c1da050b1b15e7902660558f300ede200ee02088a9a1c6a327644965c300ed91c0ed446e380a8ffb184914b1e0ed653220ed03468b9107eb1a076825a3338d8b076e8b07e9903e6a111c1cc6011aff669718cd03b58e9a07632db2cba781d94401dda40e39c6012a61eda2f68134248a171e1cda3b670e5a3e0fd4220fe0344c39a03988d0b362179639605ad07b485ab98380edf2ee78f5230b4ac4dcd8e302bd336608960e6996b1c59a340ed32668009d7ff180c9ffd9845847a007e92f8f444455a625618cb9c256d0f68120fcb12952c59b8741fb0ccce127489c07e9a71af1c99f3c0fe0164c39a824a239d3048da0e84583f80e12167455a0441db0d6cef6e316505c483f2d192910c0fda26e71620248170e671a31ec5980631fecd (by decide +kernel)
private theorem k105 : Impossible ⟨⟨18,19791209299968,300⟩,⟨1036,13228499271680,1061362⟩,⟨32,1099511627776,1024⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744176320 _ 0x44f8907698b492e7075b46540e83f609d9c716ca83b649f9a254c703f3488d34b02cd9244c399ee9c72ebaac44d0f15698d570f6c1b3048c0733cb5962d6468b31658816076e8b076c10321cda64e70098fff18707530c4c1d9218987774c13491666952a34a83b183871c1cd34c686fb50a131a0eda1e9a1ece129e241fb24ed83854d0d0e680b364c70e75468985c20608873169e3c1fb464bba460983b44713336978c2c92b92076e1207ed0b2a922dc4a81a1624c2c8b73513a6652c3d9db8c70286ff625691c3b11116e1d518091825e98f5351551fe6921e0ed11c1c1f9a3c1d92716c903b389fab1ccb362c1da638f870ee6a2b4072e07240fdd243848ab54983f2c71a262ad00e68703f6092a87f40e2b1450552665bef340483fd8c05a9fecc (by decide +kernel)
private theorem k103 : Impossible ⟨⟨18,19791209299968,300⟩,⟨1036,13228499271680,1061362⟩,⟨32,1099511627776,1024⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k104
  · exact fun _ => k105
private theorem k108 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨140,13469017440256,18034⟩,⟨32,1099511627776,1024⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176384 _ 0x81107690834b62ccd03b804259007ed0807ea1fb3c42a07b7442a9a076f0d48503c3ccf1a906c59c2212cf0b376939234403b507da6212c41b0ee8883e1cd6107164e2b87b50d98f463c1d9279183f706882c80daf95f7607a60241ffcc10a04058737ca89288057ac214092ad648db10b440a120e65925a0f6aaab4459b2c2bcc1e988c887335289369a1edc243040b121ccf100ed945ea5cb01e0ff6c0c280eda3a4c39b83ce1a2038cd2258e83f4c80b076a0ff7159903160603f7580595342bd726a058b877649900e6a26b36cd932068a87350b5a44144683b51688150ee60d241cd36de481267fb10201d8807680b341cdd2a91805b9820403b4042d07b7cfdc43458772442aa61f16543bba7ac4a81f166c0b18301dae9a30d8774937b264ba90b33c43011220fd732a22c1f985cb99a49d1a804bffece (by decide +kernel)
private theorem k109 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨12,13194139533312,114⟩,⟨160,1374389534720,21508⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176384 _ 0x2c90241d962498737041d340edb300ed13ee788100edd12d490d03edb162c1db03ed17f670b201dcd125ce0b076712221dcf162c1d9a381dae70f9b6253c80e0eed103a1dd84d7e6d946b8401d9c208205a1dee88386858737c483b40aa634c80b160fd6120fe15a466c081a681fd021703dae2d48f0b76c5ae2b8bb45190167d683db848f1adc5c07dbfda881844100eed1f201dc910921fd11278783f7099ba41807ac87b6d0100e68885c0fef8d24a82ce3da634e03b804972421712cc8f7518db080bb0903c1cdc169e9a2ed23e68583b3442d13166c2caaf530d9c0519fecc (by decide +kernel)
private theorem k110 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨1152,309237645312,1196072⟩⟩ := detected 38 70368744176384 _ 0x44c95341cd444341dac3fc82e5c1da4212c3da87ecf1a201db8501fa2412d4448f3699b98217c4120e6d1207e490403ca83b589ba25948e0d0767ac8b22405ae07f48d5a8f8c042ffda62481507e590200ed61fec904b594d1fe40b229030b87348d59e3558683b44583b20591205c71a4d8d4109e4c803b5848b340ed7205ad16ce0381fece (by decide +kernel)
private theorem k107 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k108
  · exact fun _ => k109
  · exact fun _ => k110
private theorem k111 : Impossible ⟨⟨18,19791209299968,300⟩,⟨12,13194139533312,114⟩,⟨96,1649267441664,7178⟩,⟨1024,34359738368,1048608⟩⟩ := detected 39 70368744176512 _ 0x1d34c8d07670930641da44dc810314d48703b74d9b83520483b7c9db674d9a381cd0103121345da4b8d138c0401f9a387881a2ad220401d9a3ecc12be341d9caa6c1db82139afc6d60eac1c1fba1c1db62108774c70d0eec084d1c0ed8276d093460603b34683b4d15a0918cf0c441ddd1a68707720724260bb4c3a107660707f00e5c0f6eabb63adaa040ffec390100ece1a308962638d80ea090601d9a4c80733d3bb42528e204868ab3040e1e0ed2266b8d1c4082887b6cd7ad71ce170768902c902dcd106d70b03b40b99e3c68d07eb0d38d02dda0e4958a8eb41ed98341d9c0253ffd902c6ffea10306c1db45519b0eea10260ee03a0ed6307cc3af2fa0361cdc36eb9a1eae588af8b3706185716665747aa0f34a359c48f1d07e79f540f6c075e2660779260a8907ea1c076d1f7330d9a3838e121ccd2a1ce95076713340dae0c076713b22a0301fac501fae58a1607e713335dba40249ffc8228e701fa440f87378e97321cd81250398738241da4904c1da835703db2ccce12241dc06090d57120fce27640d261cd48467871e78a03f684175216681f0e3438734cc83f51178d1c0eda1c0fdc0e0fd01aa8b02fdb77e8923a0ed91e1c39a86115ac0305ffcc0334ff60dc5fecb (by decide +kernel)
private theorem k112 : Impossible ⟨⟨18,19791209299968,300⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨1088,584115552256,1118264⟩⟩ := detected 39 70368744176512 _ 0x161a0ee26422aa1edc1e0ed22a441d9e5090d24a22dc954e712552a0fd41e5dc722541dc04892718166a1e554917e7bab309a7943caa1fcd1a546140e6996f248ab874f0f6917b3ad38f4c61621a0ed72430703b44a13355d7964938c1107ea0938441daa4dcf12a83ca87344bb8e3544383f58c03b64927181c0fcf2e6a3f3303a61722b21fd35d18381da43fc6971e0fd9285ad80ea64459ab9bcb0211ff641b4b480e9a1ece0eb81c907334b99248883b75609db24921246920ef0082c0ed71fe8b33505a38907670812b21fd10e1c1da420999e1c70d07e9240b2e78d4d2e60c0e0ed80e96615c79a41c61707ec137384871c0edc1e0ed7248ad30e381da4381dae4c70735091d2660711b32299a3cc092a0fd74e22921ecd182c39a4e9c801fbffe083dfed0 (by decide +kernel)
private theorem k106 : Impossible ⟨⟨18,19791209299968,300⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k107
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k111
  · exact fun _ => k112
private theorem k99 : Impossible ⟨⟨18,19791209299968,300⟩,⟨12,13194139533312,114⟩,⟨32,1099511627776,1024⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k100
  · exact fun _ => k103
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k106
private theorem k116 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨1036,13228499271680,1061362⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := detected 39 70368744176512 _ 0x40c82cd87784f03f3c58483b80d03b40fbb840a91076793076e1f35070e076e09077190076b89261dd946541dc0881da696584950e6d32fde6c1b3a0ecd03f7891a0e680f63342cce245c1dac389b927174483b68c10356a1c5e380fdf2c0ed8288dcb014bff6615120ed818255c3fb440c9553166a3a71c5ad0e0768941cb0381da24ec91238883f4c9b993acd32241d9a8e2cb87768b910e67195a0fee0f2e2c1fba4ce022aa963c1d910769a0ba03955a16ec13550e0ecd5a2fe80e32aa3c68777cd15564d1ee58f555f2ab21edb37638b2e0eda474d2f61cea68b590f6a9b34c04b7fda86c783b512d247ad2a0e1e6c0e261cd1169c2d543da85fcd24d04c1da0b86498e156896076c1b1e0ece120ed53765dab1c060ffd9808cfffc8 (by decide +kernel)
private theorem k118 : Impossible ⟨⟨290,18829136625664,75484⟩,⟨12,13194139533312,114⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176256 _ 0x2ebe30e07340b03b64baf93240ed92e67965b34ac1ed118be1ed74fe1d30703b6471c0e6f8b3e2c1d9e4cd22096605bb549d41878c8b221dd40eaa2cf83f3cb9b42cb1415684cb34594076b9307e2cf955a2449d61ca62c5ac87b68d99a2ca8c07ed1156242cc917280ed926e9bf31c3a9a9124b0f66074d2e2cd60eac3d3060f0ee99eb52b18c4d30583ba648d5a00473ffc717280fce120eeb1b2ea82ccc1c5cd83f54a83f58f99a7570919076694076b2332c72e10076913220ec65ac34903b50893332238e034bfec9 (by decide +kernel)
private theorem k119 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨268,13331578486784,68722⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176256 _ 0xd220edc200ee0249a341db64ec70e70383b34683f24f9962c9092e1cdc2d6441dac451c383b397c803b551fb21c48733c9a4930765c1db2245a69d1ded0d5a531a0ec92f670d5a160fc927ec0d59581e24bac8b738e8e22b03acb736800b1fff50fb20d076a8e07700e120ecd128039b67dc483f504aa07b4470d5416679407e38e49120fc72e483b9a1d3548b0f31c9a3c1d8e5878736c783b457babbdcb01eeff625223a65f0e8d6059aa1cc9d156d89266478e344727995b260ed536e5874b308e1ecf12ba1ed90e0ed30e24703b74783b4cca2f52f7a11e0ece83b54b83f2c4a78e1a1dcb326bdc12a248e8ef6839936449170e6a9db400427ffac05b1ffcc (by decide +kernel)
private theorem k120 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨80,2748779069440,5388⟩,⟨1280,171798691840,1376308⟩⟩ := detected 38 70368744176256 _ 0x12613a4839c8781dc0495da0993581c2dd4456899471a30759e2438e520e921fcd3d6589643896583930eed8b126039e0e6a1a364624872c1dd92e67e430e3c5ae8b07698b49220fce4c2fec074f164c75a546d5368eba1c5873584a7994d1e69871a1c1daa4dd828581dae1c1fa634f99c44d94076b9159471766a7348052bff872c2d007490fef8749242cd5241c1d9c30b16b64ea49e161cd32e624e992a0ed112491c98ef583ac8d223acc89678959120fdb0e9a1ed2129a1ed12e24783b384a39116662375b17a80495ffd0 (by decide +kernel)
private theorem k117 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨80,2748779069440,5388⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k118
  · exact fun _ => k119
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k120
private theorem k115 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨80,2748779069440,5388⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k116
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k117
private theorem k122 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨1036,13228499271680,1061362⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176512 _ 0x28a6341fa23c58f076697266353c9924f0f659b324d9b07688907e58f3aa43c599acbc70e962c1db0aa1c1fa22d25345db4b38f93367c1f9a454c3fb464883b4d349d9d0bd026b2681fa8541db03924829298e1e4ad116241da6241d9a9c7ec7d4660b3064b073260ed21c6439a0454c90b72449926481f96256498b3388161e4c55a902c716581db0ba592c3da6413b9a6c70e07e48e07e88e4b12381db45dd42c6c81607670e580fe5a6f376d9804c5fec8 (by decide +kernel)
private theorem k123 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨1040,2233382993920,1065316⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176512 _ 0x19340ee2185c58af20d03b180fd516401daa3ed32c441db260a911569904c0f65b2b3c808076d0c2c40578e8bcd2e44d03b34403b403901a1dc403b58b0b327073a6595c803b4461218581d8e3fcd6567808cfff1e64883b32403bac21413c5d9a216859107e69733040d07658b076988076627b1c041bfd9248403b60683f5439207699426eb092e341da220b8735515963d689891e6498ab1c39d5b100fd12e6b41740a88076d9507e7885a162ca0776cd5a240d9515e687aa6601097ff1e341db04d543dd01d6c3dbc4c1fac1d3c383f68983b78fdb84c1da0594c983f3c9d9824483b48b1f166c68af5c492502c3ad1185944483b6c69ab1f1fa860d1207678d07e88c2c35703a887b3cbfb21c383b7498d2c40559e98c38d220edc5926543b9e251d3d647f98facb362c883f58b910e6622f50071fff9007afffce (by decide +kernel)
private theorem k124 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨1088,584115552256,1118264⟩⟩ := detected 39 70368744176512 _ 0x181c1db0bc1c483b387fb230f09320fcb2de8930e24483b48b5aa351c883f74483b48483b38883f2dbd870e0ed32434609120fd226e8b233c489076e98341cd912b2b0641fa650d99e5071307ee9307e69f744c0e1a0fc70e0fc613076c1226e499221dd51239753544999f8acb01aaff64164048b83b3c896076a0fb4c62d14224c60731cf1921d70483b4848c0eeb9236a8301d9c5cd385e6871e301fa61c1fa29254d0773478b0763a687221dc946e95e7200837ff931a0ed26a6622aa1c907768b9b025352c3aa87f0e44399ea0e00e9aaa3c7a887f2cf99021096260fdb0eb0904879ae1d88a9b4f0f659b33442d2b08520f6ba59ff47cfa84584a83b703a907b39203922e0fcd26e48807ec89560e0ec84b3c1c1fbe5d48aa407b24bfa71ccf40ae3cb0774891707638fb244a057512c0fd236e452f5007cfff98086dffd0 (by decide +kernel)
private theorem k121 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k122
  · exact fun _ => k123
  · exact fun _ => k124
private theorem k114 : Impossible ⟨⟨34,18691697672192,1108⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k115
  · exact fun _ => k121
private theorem k127 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨524,13262859010048,268530⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := detected 39 70368744176832 _ 0x20c04882c07f1aa8a03b797cbbb4646ad0b34c82f1724741fb06ace1c717488e32b02cd644e512300ed6364d40983f7098a076b1a1e58399fb5c916076b8fb3b379698803b88b14341cc8200eec9807699c3e60559a453d68c8d0e6818076b277289ac94261dd814bc641dae38b99d24646925d362dd043eb5df2c071fff8c454d7c8a507b48aab07b60baa8f07eb102e668d561a0fca1ab41ece343439905156176a4471804bffd982cc0e341cd222b4601d9c4ecd2c341da43eca1445645130e669ab40d8e240fd6584b24a01ecd56660c2c301da25c683b307d9434b8e15e90a1a601f9c4cb59774ce91076c0b07660b242c1d984dd726a4281d964ed02298301fb2406a52d131e659307693af3804b3fd8c06a9ffc7 (by decide +kernel)
private theorem k128 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨512,68719476736,262144⟩⟩ := detected 39 70368744176832 _ 0xa2c74a14321dd5384cd181c628583b585269a16eba3748dae8a07689407e58a301ddc30281daa501f966ed0a667112e0ed82a0fda1c4c883f54999a38d1507699372851d2c6439a86d703faa9bc5258d076b8d1a0eda2a4dd85ee900b67ff190131e6439ae44a83b509937606a914321cd8204c399e9ace0cae3c1da82d5c3fa42d3c3d9cceca20541dae40d8775870e540f66865b58205d5859a87dcbb4603f3fecc0c9ca659483fa834a0732858b07690a3855745ba89ac50a076a06530fea9ff30d232999580fe9271fb40053bff8e32341da848b12180fda26e48903b3862c07b64ffa654a03b68903b2a4c3bb050907339bd8c30b2b8d4c0f698d07e90e4c0f6a3731a581db0ae51343da68ed00c2c1dacbcb2301da02d583dae19583d9c7d647a58f34ad994058dfec7 (by decide +kernel)
private theorem k126 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k127
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k128
private theorem k130 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨268,13331578486784,68722⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := detected 39 70368744176320 _ 0x9130f34c04180e911deb9c2464903f60a1a748ca50a03b68e83b708a6f5890e076bae0e301dc72bae911eeb16570f680e38456082b07f48f78fbac62c581da440396b3048f910e0fcd1e8e1ed4488e4c1da4381db4708a6f5ac99834683b1d3c3982ec0ac4bd918b0b48c3ed0225c603f5899a989c91cb8811c683b3cb83f30b0d0e68924e300fc70e0ed61a0ecc57e8104d0e0fcc18b2ac2ecf4fe491486cf920767ce9415ec17240ed91c4ccf309c74b0731c0fdc467c7971c6636f1c0427fd8c04bffecb (by decide +kernel)
private theorem k132 : Impossible ⟨⟨65538,17592722915328,4295131396⟩,⟨268,13331578486784,68722⟩,⟨48,3298534883328,1798⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744110784 _ 0x18903b2c3980ef2124b0f6d8d4c0c48398e191c3fc49ce02a341d96581f986ed11618903b683160e68931896181db44ed884e497472e6c39c449183fc03438907f00c121839ac98d1abe4c89307662306221cc90e0fcb0e986071d246a870c0ecc0c6d1c5bc02d303da2cdd40111ffec86564e2c0fde3a1c8877543a8ab0c1e65914b0f69955c340ec60c0ed1180ecb57ea00867fb2670c1e381dd71ab0ac2ecb2ab01ecc1cb8926d6090b32c99b0e6b92161dc67c639758542c251c30b33115a202bffecf (by decide +kernel)
private theorem k133 : Impossible ⟨⟨2,17592186044416,4⟩,⟨268,13331578486784,68722⟩,⟨65584,3299071754240,4298120966⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744110784 _ 0x171a0ecc1c3160599230483b607da648e83b61589170ee62375032887b5432c160e38399e381fa6657d6072e87f5924ff9860383b49996cbfa9bacb (by decide +kernel)
private theorem k134 : Impossible ⟨⟨2,17592186044416,4⟩,⟨268,13331578486784,68722⟩,⟨48,3298534883328,1798⟩,⟨66560,34896609280,4363125088⟩⟩ := detected 38 70368744110784 _ 0xa98076d8e26bc685b9707ee1c1e0eda26a81ed63f658f3ab8241fb42d243fa8641d9ccccc165d44e15342bce220fc59f30581fb25888733d33a8395c703f5898e076b922668af724046bff981c5c1f9a61583f982c1da83160983b68917380fe026eb0d9165c603b70583b48a83b51599e586aa1e165457b434a07334501db03cd1815e722f4eaf9203d5fec71848b83b70e9707698ff6c8a68f166d094634c0c076e970769a6354db1121a441dae9875483facbbc887076726092e3d3075b08d356c719256d45f504a693076c89510fed893a1dda2624cac0eb588ab9707ec191e1d29b5f1c0fd3356a3db300483fd96063fffc6 (by decide +kernel)
private theorem k131 : Impossible ⟨⟨2,17592186044416,4⟩,⟨268,13331578486784,68722⟩,⟨48,3298534883328,1798⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 16 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k132
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k133
  · exact fun _ => k134
private theorem k129 : Impossible ⟨⟨2,17592186044416,4⟩,⟨268,13331578486784,68722⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k130
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k131
private theorem k136 : Impossible ⟨⟨514,17660905521152,263428⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744176832 _ 0x204c7870e669a220ed01f6a8d3034a8734cb79638803b4c7ad07b2c695320fd326e3bb318c8d240fc70e9eb2b43fc6166561351c99a11bd42a38a83f2cc190eea0d1c0ed45b27688e4d0f67911a341f9c4dd00fb6ca9b3a40398e9654c1115e30b0c0ed01fed0f5d385058f0e681e34859c470e9c1fd0160ed54ee6809bffb303aa16262c39982c1fa230b0b15e816595516a81ecd1896505baebcc30b076a2c0f500c0fcd276b2ff383954e5d4b36b8aab23fcf0c395861c0eeb9af50383f42d1a40423ffca (by decide +kernel)
private theorem k137 : Impossible ⟨⟨2,17592186044416,4⟩,⟨524,13262859010048,268530⟩,⟨48,3298534883328,1798⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744176832 _ 0x71c55300fdf3c496c598e34c0734c3991c0fd826ea1a4751284c39aca47dca1e50a83f29708a80a5a2838c07348d58f1c0ed6304dd3b4e595243560bac2d0bf387180eea0e51300ed627e517581a0fd022587130e64ed45fe58d2c0ed4140fd22c2c80af145c5170e6796f4e578e0365fec614b035446a587f3c6ad0a07e913f383298607678a1c292c59a2aad014b4441da438b98e0237fec5298e5a0f6c0e2e541d9aac5cc98d222ad22ab034aa687b48b03f0ea0541f9a4fd380630a56140fd738356498b7394092787f1df596035bfecc (by decide +kernel)
private theorem k138 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨768,206158430208,458770⟩⟩ := detected 39 70368744176832 _ 0x61c2c1fd018303b307d9a186061a1cdf4e3570060e0ecb1c0fdc376d8b1a1c60e74432e2b061c1cd118393c303f44bb96eaca0e84c8a301cd70e60398c28c160e5c8fa231543170ee78d356766b4ca1907630607ea86169829503d8e6ccd0c28a03b6099ae2d28a03f3c3070e6b87320ecc2987b50e7ad20ce0156ffe90c544a0eac1fdc0e0ecb0eaa1c587330c1ab18685190e6c0c07ea22b4c92c175a0f6a18300ed31fe52fb1830707671d076e0b1a7058ab51919e60513076b92580f6314409a962d503f947ccf165c583f58796162acd4c64d8c383b5c90b48481dc05cb78c28b14156ac9730063fffa206f5fec5a3861c1ccf0c3439be381fa6441d9838d932238ca18381db01c1fa66ed5168450a076b8e4b0feb074b160ed62768c2f0c78683b483970ee586a78b338e92240fd626660e3844383f34b7942f8ba804ebffd0 (by decide +kernel)
private theorem k135 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k136
  · exact fun _ => k137
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k138
private theorem k125 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨48,3298534883328,1798⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k126
  · exact fun _ => k129
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k135
private theorem k141 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨2060,13211319402496,4219762⟩,⟨16,2199023255552,260⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744174528 _ 0x44e92201ccf1eb41fcc0e1c1dae4c998c64812180ed72d6714503a401fa618f03b6861335c7ae23901e694a320707076f0e07ee95208bcd0ea850b8777c9271350541e0ece2fe88f220ed40c40a1c1c6926334618461e0fd1261ca0ab48e2e87f39d19002bfffc9 (by decide +kernel)
private theorem k142 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨12,13194139533312,114⟩,⟨2064,2216203124736,4227460⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744174528 _ 0x5544ba887b3cca90f076713f2e0fd01060403f5cc1807690e26682eb187231b460f678e460f6b27b309162e0fcc249a645ba0355c3d9c3574b8f2c1ccc1e64f961ce83132062887b180403fd8e1c383b58883f609268f1a441fb84dce2e341d98741f9030887319598f521e0ece2c18398e8dd00135ffe4964e1c0ecd1c0fc8189c241dac4fd1260ec6108c447077313460d102bc95ce2440807ed0e07eb861060883f64b79a5ce9815665171c6970768884c201da01cb913838db1a985d243d8e5ed626544130e680807648956472e5438af40f59d27d90156ff6781907ff1a241d8e357c70b7203ab9d4e0f6917b70429249d20a41ecc1890a4923ec76e63100ea44862e8b36cf5a2191c403b383070e64891a0ed15c27690938241da21c30e1c0ec926663235fcdac04affed4 (by decide +kernel)
private theorem k143 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨2080,1116691496960,4260928⟩⟩ := detected 39 70368744174528 _ 0x8d452594731a98bf54603b3c4931a301db05ada0e34d074d0f6b0f07e6114c0fe4b6f1a70b0ab5098d2e0ed4300ed12e4488d0e6616b244912eb43bc3a607b3f13905c92492540fe6074c309ca44dcd0e2538b09530e2dd24464617188e3500737d60603f64383f24491571a0fd4401c49415e62db5b4ba02539638aa1edb303439ae20883b5cfac87b1cffa835603a91a605217e4935247323dd475660c0e0ed80e0ed2281d50ca60f32470c181c39ae5acd1a652470eb2365a00429fec6 (by decide +kernel)
private theorem k140 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨32,1099511627776,1024⟩⟩ := by
  apply branchImp _ 11 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k141
  · exact fun _ => k142
  · exact fun _ => k143
private theorem k144 : Impossible ⟨⟨2,17592186044416,4⟩,⟨1036,13228499271680,1061362⟩,⟨16,2199023255552,260⟩,⟨32,1099511627776,1024⟩⟩ := detected 40 70368744176576 _ 0x4190d83b68c16207055a44899b2239c91ec4401da854ba787b69399c3c8300907698e209e2dc70ec44c1db44ed88de5905b1c0fcd2707f70d2707b5072d0f076a912ee70d1815e98936604a887b4cd58e020dfec60e1c1da69670b230eed92470fe78b4746926c1dac1c903b607db2cdd11c24d87261dd90eb0517c3dc05fda1e3c1da4501db43d383d8eaec6dce80e120ed31c0ed820a244707318803f51f7812cfff30f90260ed41eba1eda28812c88732ae2cd84467121ea65ce87368927ac0bb39405a707b1e158c24f8f26195d405db0181fb454903b5caaa2b8bb605a733848e0e63ed7300873fd9a3881d07e8a22c8098e76872e8b07ee0e2a1cd046e6d2d24483b64bfa42d3ca0907ee09530fed173860559ce8cd166c1daa441da42c987334683b405a68b07ed1907699fb2482925911e6776b1888e2aac24a2e231c3bd31e75245b9624483b2cc83f4cdda182c714076d063a1dd22092694924a0f72c6c1b307ab9807e992325c579638991076c9334059107679226e48e305c1f962c1f92501da0accd16ae441db23d5d4c5d9a3d5cd0b3486970e67172a1dc9127d358499a2c6878b18e0607670e07ee915b0fe593241cd01c3ce920e688f076c0e241dcb6464894e0fe68085ffb300d43ff8e0e71fec8 (by decide +kernel)
private theorem k145 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨1040,2233382993920,1065316⟩,⟨32,1099511627776,1024⟩⟩ := detected 40 70368744176576 _ 0x3ca03b5c903b406130ee30a0f15eb134f340fcc246439a03088732d95902d65689a807b4480807658b07e99bb31ff9e280ed0162078af34611076a8d1640d3a715c9163c683f48a83b7080f07e4c603b6900c540f692375858b0769912c9a4877a840b03b2ca03b4cdd9f2ac81064a0b07ed0d5b202ccc2cb24859a6f7c901e0ff6389471a441f981d4c3db234ca6161d680d5b1a0fd12765902e2c1f9a985ccf34241dae44e0d472eba241d8e44b1ab3209a865585a611201cc70e2488af34626a9ac972470559e8bd4b9e40d55127439b65c9873584165516e59907638f321d60c83f50583f5935a0501f980205ffc0db7fd9c2544883b71346915e0e0fdb2e68091eb22cd620904c1da8201f9a249140e4c98d0e6c9db3e49984c916320edc38a21ecf1e681dae3ec90ea41c1fac4fcdb5e34903b244122e34738e21243daa1cb9c120fd22c0fd14d4d67e572c79d2a0ed8204ca8f15668928ae2dcc1a3c1db6a240b9707678fb59799054a03b404a24816e79a5d100fd0512fe6962c0ed14f12ae1fd047e66f71c9ac89530f6a1307641807eb2fb2c0923ff905c513e9845583fa66c883b4062e87b54ff962548383b5ce100eeb120765af750a0c2c4102687b4c4a1b200567ff9c0d61ffc6 (by decide +kernel)
private theorem k139 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨32,1099511627776,1024⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k140
  · exact fun _ => k144
  · exact fun _ => k145
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k113 : Impossible ⟨⟨2,17592186044416,4⟩,⟨12,13194139533312,114⟩,⟨16,2199023255552,260⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k114
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k125
  · exact fun _ => k139
private theorem k150 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨260,8933531975680,66642⟩,⟨1032,4432406249472,1056992⟩,⟨0,0,0⟩⟩ := detected 39 70368744176288 _ 0x35248ad07b6082e8d07e993b3069118381da45bd916b039543da640e12076993725999e2d585960ee78e490f691230a6a29c4ccd3a241da634d073605904916e732bf56a10200edd12aeb02fd116a248b0b22b42cd444e692553ca6341d962c989076e1333941d5934d38541fa0241fac8dcf12b8241f966560c2787f344930e6a0b076746b300847ff8e25708130e6c8938ac2ccc1860703b7461c2a2ada4c6a1a26241f96301fb04c1da240987339d59a0271fec5 (by decide +kernel)
private theorem k152 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨292,10033043603456,74970⟩,⟨8,4398046511104,64⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176256 _ 0x1624683f68e8b07699c07ec9163384c759e253d3482a87b64683f70593076c8ff59ff982caa61c4c0fed124c0f669d341dc92630f03b7ca95265c1f9a4cd0340ed875e700817fb2c413082e87f4c813380fce266d9d160ed6204cb5a22530b03b6c4a79507643dc184c1db63ed789e680a2fff50625ae0f620f69185512ac1eda2feb8924301da82d107769159a3c99c280ed0562e352558792b31af9c561e354c3da8256882b0f73062aaca90fb3a57a203d3ffc7 (by decide +kernel)
private theorem k153 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨260,8933531975680,66642⟩,⟨40,5497558138880,1348⟩,⟨1024,34359738368,1048608⟩⟩ := detected 38 70368744176256 _ 0xb8f0766a4872a1dcb160ed2169e24383b6499af162c1da41cb873716d1ba2243a6874b0fed0707f090125439ae541fb918d6382c1da01c71f0eeea31a0eda1c441d967cd3201c5900e6f87261cd5169a1c98ef69e9b0023ffec81a340fce1296685b9a2c783b547dae38483ba91a689076ca376c5af9c321cdd24543b923849a583c80b8af64f39f42c7427cd095a0fe6901a24d03b553c81ab5c6a59920381dba581da6921c49315e7bdf0108ff688157fff50e2d0b07681224481dc03fd116c460a9a07e81ab342c1d9c381fa86fd9342c1da054f9a15e894076c2ef2489a240ed82038d19e78c8f120fd712241dae964ed0129ca8254c3db23cfba369c7025eff61d905a487b8880b076f8fb9caa8248bf383930e6c17364457b2b139c07e58d470f6c9f120edd2a4cb7b0241d9c441fd733c695340fdd30924c49f3a741fd05499df3a21a80449fecc (by decide +kernel)
private theorem k151 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨1024,34359738368,1048608⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k152
  · exact fun _ => k153
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k149 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k150
  · exact fun _ => k151
private theorem k155 : Impossible ⟨⟨1042,19825569038336,1067884⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176288 _ 0x9120ec7531cb29a2fdd1abe541fa6b2926fd11e8e38a03f24983f35198a50883b3838f0e6c8e241cd30e0ec9756597470e3c3b8a348873247ada88bf2c3ada88bb3a75ac5cb1f07658e07e498248a141f925cc70ab660a0e0e659af4c92f0707688f120ed51e3839ac452470b716319a02c1fed012ba9e24e1a15e9a4494b176689450fed935d2e3c1fb048803f2515558e14ea5a48f70e3c683b14683b24a9b0ea03bd60a781dac154d413c7dc69fd72659345997e7d10e68c83f41346850e0ed126eb9324341d87263457b48dd40e15342a887f5cd9921524483b403a89b72c052bfd9c0707ffcb9107670507e594450e2c1f9435872a22a38d4b0feb1ff64d8d076285510fe591450a383bb85dd37e6807344c1f9a341fae14985076e2ea71b320a614907335391cf9a39dcf285c283b702a7a016ec172c7055a41500f07ef96076b850768ab31c82c055c221439ac7ace28b0347050ee38f07e8a6f2c061bfd9207abffcc (by decide +kernel)
private theorem k156 : Impossible ⟨⟨18,19791209299968,300⟩,⟨260,8933531975680,66642⟩,⟨1032,4432406249472,1056992⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176288 _ 0x171e401fac2c88773889607670e07659bb24992076594260ed1220ed84e5e660c383c1fa8587100eea87550e0fd40e0fcc3f65ce71e74483b4970803b5078f07690c201dd63e6709642e6862807f4cf5962c583b4c583f50824a98bb264059507e7a49af4a7f8e0327ffcd167148483f68d180e660b5a122cd43270a0e1ce3188583b54703f5858b07648c26683b74ce8f4e125488f156a16570f6631b345a9904e260ecf1231138e03d7fec5 (by decide +kernel)
private theorem k157 : Impossible ⟨⟨18,19791209299968,300⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨1088,584115552256,1118264⟩⟩ := detected 39 70368744176288 _ 0xb5230313c3fae601f9c5d6c70b31c389076e12572e698f406070e261dc90e5c983b50c111c76cc87668d301c1fbe546951a0ecf26ea1155491e3dcc124869707ea11281dd34ce449a62694076a9b72c04c7ff8a4938e8e5c0fecaa228e473270c87314d592141d9e6580d874512147ad8eb5c583b45ad980241fed0 (by decide +kernel)
private theorem k154 : Impossible ⟨⟨18,19791209299968,300⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k155
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k156
  · exact fun _ => k157
private theorem k148 : Impossible ⟨⟨18,19791209299968,300⟩,⟨260,8933531975680,66642⟩,⟨8,4398046511104,64⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k149
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k154
private theorem k160 : Impossible ⟨⟨2066,19808389169152,4232620⟩,⟨36,9895604649984,1178⟩,⟨264,4535485464576,67696⟩,⟨0,0,0⟩⟩ := detected 39 70368744175296 _ 0x28501d9264a0734cdac9416648683b3d74683b60b237388165b30bc1ed330a64c1f9c4ecd1e61249921c1dcd9a96bc61c8c1d92241db024703b347d9ecec4a8a68f2844579c7acc32bc181da8253c30b74c72486541e6b16461e0fce30601f92181fa8bccaa9104e0c4acc011cffe51c260ed20c9c1ed92074c83b3924b9a840b83b608a32d933a0ed91feb33720c0501db0449190e670e220ed522a81ed03fe34eb30b13300fce30303b8c18483b604ac07b54fda0716c72e07b446910e6627753d19e0545fec7 (by decide +kernel)
private theorem k161 : Impossible ⟨⟨18,19791209299968,300⟩,⟨2084,9912784519168,4269786⟩,⟨264,4535485464576,67696⟩,⟨0,0,0⟩⟩ := detected 39 70368744175296 _ 0x2471c320edf2c4cc03f38999e30c8c07ea13312241da438c0735cc222288e8774cd19b07da2c3cc83f487ab270bb280fd7189e701faa3d503db48ecd244c7170e6b0c34e4fef1c69d360ecc2e341d8e3ed126301d92241fb22488733d59a97ad0189e681db2301da4313974603f24bda83164603b589da038603b74b0f2eb0447123256d9a0247feca2e341d92241da81c6a48b778d2789166707283c1fa450b8732515ac3860c301cda24241d9a3d6898d1c49d64789e514280eca12941fc70e923c5bae1d25505da24d1c68a0e679773335a004a7ffc6 (by decide +kernel)
private theorem k163 : Impossible ⟨⟨146,20066087206912,18796⟩,⟨36,9895604649984,1178⟩,⟨264,4535485464576,67696⟩,⟨2048,17179869184,4194304⟩⟩ := detected 38 70368744175168 _ 0x94a4d51502920ab7050e07668ff8c883b6068a3098341fa270f1b67cb8e281cca44981fcf1cba1eca250a076e0d180ed81ff02bb6b3d8a6012703ba89829255c5d92500ee53a4cdf32803bbc2581904b007b7061f34c51a300fe014a87c5bb2bcabce0163ffeb113e38c1d076b22380eda1c4cca2c0ed41e70d278d5a0f64941a64e14076896b5def9824bac1f640f700907690c4d0f6a8a49140ed7180fde240ed957eb6b701f7ff681a62140fde30492859ac255cd22141dd61e79cc18a0581db038603b607da494becc0a07690a5255501f6a1228301fb62881a33a53a20355ffc6 (by decide +kernel)
private theorem k164 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨392,4810363371520,117874⟩,⟨2048,17179869184,4194304⟩⟩ := detected 38 70368744175168 _ 0x1e34581d9707f00d5d593c6c39ac6ccc36c4681d9607ec96321ccf58648d5e363439b25891b076b8ff319589573a68792350cab2d8d530fe88c2424d0735879a351f38c451af98076e1d3e6c1dac4ccc4444b83f8099a03d5d40d83b30bda8447a68f07e489076b262771804effd9c48d8e1a4c1db034e83b5cd13354e30b10f07691a36e34703b74903b58e170e6dab750493593aaa1ed630241dba4cd16b1c64e03b5869c0e6da2f53118c4cf12180ed8385c6873387a8ac96284ad544ba68617342ad62c9e6cb83b44bba8f6c043ffda00631ffca (by decide +kernel)
private theorem k165 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨264,4535485464576,67696⟩,⟨2176,292057776128,4472848⟩⟩ := detected 38 70368744175168 _ 0xc30541fae6ca03b547fa4601d9430b03b5cb2e11166923724792124439ac48497076a1371832a07b3211a064303b3d68883b5468d076b86205ad2360eca95624a0a07e8106034943dd214b6281fa440303f451bad59ce (by decide +kernel)
private theorem k162 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨264,4535485464576,67696⟩,⟨2048,17179869184,4194304⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k163
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k164
  · exact fun _ => k165
private theorem k159 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨264,4535485464576,67696⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 11 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k160
  · exact fun _ => k161
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k162
private theorem k167 : Impossible ⟨⟨2066,19808389169152,4232620⟩,⟨4,8796093022208,18⟩,⟨264,4535485464576,67696⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744175296 _ 0x74e0e0fd32219545bba381db02549851c32907b44ffb21938983f603ac07b24d120c1d603d926ad08d6a1e24381daab049443fa840a110e678932507aa87b44d58e397cd03b416c499470e0ed42ee8b731804e7ff98353c303b4060f0e672c862c181d9c1860732515a818a2c0f07e8a71b3189c68483f655d18603b5032607b35dba4493c783b4432a07b60ca687b384a9160766a797f329f8e0449ffca (by decide +kernel)
private theorem k168 : Impossible ⟨⟨18,19791209299968,300⟩,⟨2052,8813272891392,4203026⟩,⟨264,4535485464576,67696⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744175296 _ 0x34887076b073a54559c1cb03b548133244ad161a1dd92ee78f530e3839b040489260eda0c4dd5736a0d280eda1e0ed0129c70907734b98f076a8d591a0ed4491a0ed14763a01e38483b64483b508a671804f7ff966c0c0fe11c8e1edc1cac1ed20ea67888707e4ab1eb548aa1307ea8e2c0ed21fe6abb400477fd98454c883f5c697220ed2266a18500e0ed627671b241c907358b5983ca271628916c59a065743f9a38e9215e8c5318e0f3a0fd50e443bb230d2787241cd635e312320ed14f1e0fcc3f68062a3c307340827ad0bf486910eeb3a7380583ff9205e1fec72b092c1dd42caa505bba4508607e7933406300607ea93f1c3a70707eb13b48618460c403ba41950b03f4130bd9c4d44b130ee7261b326f19a0393ffca (by decide +kernel)
private theorem k169 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨264,4535485464576,67696⟩,⟨2080,1116691496960,4260928⟩⟩ := detected 39 70368744175296 _ 0x4b00d241dda32341da83ece1250a03b5c998e3478715680d652235243db2594c3d9e1d4892987b54d2487f393da96ccc269824c0e0ee38d32301f8e4ccf1a8e1ed41824783f5c603b343ae934e1e6936f40042bff941c707076b8e4f5517690726ba3c6920ee4aca27584974d561c0fc7247bca0e6448e0e921fd426c03d296cc2b9ab449251a560f6a17b3309a00389ffc6 (by decide +kernel)
private theorem k166 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨264,4535485464576,67696⟩,⟨32,1099511627776,1024⟩⟩ := by
  apply branchImp _ 11 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k167
  · exact fun _ => k168
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k169
private theorem k158 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨264,4535485464576,67696⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k159
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k166
private theorem k172 : Impossible ⟨⟨146,20066087206912,18796⟩,⟨36,9895604649984,1178⟩,⟨8,4398046511104,64⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744177216 _ 0x38a252d0907678e07e912595717e60a2a0ed91fe98e4c1a0fca180fda1a3d8059a4ccd614b43888735cb83f2478f591e0ed6320fd43fe64eb1a241db8ae29243d9e3d2852907b515cdf98315950c8c0ee88e1c0ed81fe6b374c041bffa06964503f7d6c7a6a88a284bcc18c61edc22981ed014ba281db4315ca8b31824603b5c99a4fed6149564ba487b5170619180ecd26ed892aae4850f07ea1e34c7940e6870b38089ffd96255c89138b42cd330921ecd120ed01e301db035543f943d3098b7459b9628d8f4b4d283478af25109076d0fb30503b424d9c0321ffc6 (by decide +kernel)
private theorem k173 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨136,4672924418048,17488⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744177216 _ 0x9220ecb1aca1ee31251745bbe6cd132e50b0ab40883b4d6a89265d08924ac2ddb3e2ca87345a5982459e2630587765745a992203ad61e3c1dae2c1da450f9dd3604ad91120ed42e643b9e3d654c5f962d35444930e6a1c203c803b487db735bd38c24c83b5c483f6cb960e6894263524483b50b99818baa94076692129e4859a6b9d026241da8ae352c3db240a8d15678f565b50284cd2a460371fece1a30c03b712469b385039985ad024ae3ca03f24c925716e62ab1892641f9e35543fa68fd612541dae241db4241da43134d9c281cd035eb4ab2c60f160ed716b61ed12e3c1da0301da46fd42e0ec9a6671124341fa640b78c057ffeca (by decide +kernel)
private theorem k174 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨8,4398046511104,64⟩,⟨384,412316860416,114706⟩⟩ := detected 39 70368744177216 _ 0x148c181fa829803d9e3450f362bc924925068eb304a68607e60d07691751541767b3b4c597240fd10c481da83c4a887b31b1a024983b503130768140c4032687f44d59e2c583b64583b34603b48903b3d9d95f8c613320fcf2830903b447f9430887334483f186a514141dd12e6813513250399429443d98506a309511a2cca3d67ce31278683f30a101e0ed31fec10572440907324d594494c69018a63c5b9f347cb9604fbffce (by decide +kernel)
private theorem k171 : Impossible ⟨⟨18,19791209299968,300⟩,⟨36,9895604649984,1178⟩,⟨8,4398046511104,64⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k172
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k173
  · exact fun _ => k174
private theorem k176 : Impossible ⟨⟨82,20340965113856,5548⟩,⟨4,8796093022208,18⟩,⟨40,5497558138880,1348⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744177280 _ 0x5964c910e6795220ecd1fe51543f964c783b3a0fd5125c39b034d87371bd9844603b255cc83b34fd9c5488907679371a60683b395c6111a0fd726e4b2b1c6183e301d926c1da251745950e6997358383b3a71a41cc1b07e9873ab62dd112901dba1cc07354fbae60726adac991c24558e98cf0e2c483f496c4ad870767932e68891a1c1f9c392478b73137ad96d401d5ff65c683b3c91b300ed61fe60f07e391572a0ecf185cb83b3499a8bccc9b280ed61c8e6bc90ea8b6aa316d1c5f928fcb2c30903b1d2c58c0e68873e0ee018ac1ed13fe6872c6c88e3548a78d076913bfc6981417ff40c914d12a61ed5126c383f6499b41c1d9c649a58b740d312c0d500f68ac9ff1a6960383f64f1b0e6ba6f3c387076c1807e5875d0f6989301cd50e1c1dba4c1daa3524a83b4c9d9cded0f66a1c3e75007388e03f78ba69207681707e72d9165c39a22d68803b64803b44803b355d9e3ca8e0768137246ac9834a03459a22c82889160ece3567c1f1c0787fd9808bbfeca (by decide +kernel)
private theorem k177 : Impossible ⟨⟨18,19791209299968,300⟩,⟨68,9345848836096,4378⟩,⟨40,5497558138880,1348⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744177280 _ 0x587076b1107e4911e922cce16ae4c58731c583b3d1b874e18441dac4c1faa8dcd161c1db62c1d923964e8f0e688907eb3eb483b02d0c07ec89076918550fe98f3e44559624883b5cf970eed0c0eae1ed2656b12226878734c6a887f24783b2d959c02f3feca12241da4b6481da224787358c91165c39ac3c88733931947c583b38aa7ae981424983b5d3cd7b239296c98f346afa834fa2634a40481da2281f924d8c703b505a0229288c7320ecfc9660128ffb129e353c3da4341f873224f8736cb7a65c683b3c38907698fb513dac7cb03b1cc03b54383b4c8ad8d07eb8d07679ff527d942924a910e6e0d120ecf4d660934381dae1d39245d941ca0707e7a51734cbad9c600f6f0f474e17e487281cd1766a9240503ae87f683a7941667072aa82cd11914cd01afffe58b03b1c3970eea964f0f6689348e3c77982488d07eb9331a54503f5c3ad07f4919a83950883f2860c590f6aa774c05cfff960a97ffd0 (by decide +kernel)
private theorem k178 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨40,5497558138880,1348⟩,⟨320,687194767360,86044⟩⟩ := detected 39 70368744177280 _ 0x50a83b7160cabaf8bf68789076b9526e70f120eca300fdf2c2c39aeadc70e96a22fd30e60a07570fe791283ca8e74d899a25544aa87b684970e63950766890e44f0733d749875516e6ae7483a907241dd31e486920e6496b2db39c02a1fed0326124c83f5d54383b3482c87221ccf260ed44669114f571a9e1fd220401da23fc3a90f07e4a597f4e879c34383b486930ee88f221cc95d6500e2fff32b45c1da8356090b72ca10076b8fb3859755166895280ed21fe513220ecd26541da43ed026481da22c9b930cc70e2d6882c87f78503b345070ee48720284870e6ba98707ea890766b63446a8911a1cc90e49405b96352c3d9ceac05abfd9e05efffcc (by decide +kernel)
private theorem k175 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨40,5497558138880,1348⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k176
  · exact fun _ => k177
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k178
private theorem k180 : Impossible ⟨⟨1042,19825569038336,1067884⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨288,1236950581248,74776⟩⟩ := detected 39 70368744176320 _ 0x16a08e3438775c99a076b0e266a0d26961d5858b340f59e6978683f6090d07ee0f0768075b1a5078774459e73aaf923c383b5d7c6960ee7258b5649120ece120ec7476895571a0fd626343b92241db41cb0907689333a55a80299ffcda891261cc90e0fce0e0ecd1e0ecb560e2c1da4241f9e453c3fa6afd0e666114f2e25343db84950e2887b3cbda04c79b076a2b1733079c22581d9258e27a88f34070f387478733849a336a19602ddffc6 (by decide +kernel)
private theorem k181 : Impossible ⟨⟨18,19791209299968,300⟩,⟨1028,8830452760576,1052978⟩,⟨8,4398046511104,64⟩,⟨288,1236950581248,74776⟩⟩ := detected 39 70368744176320 _ 0x4c983b7c783b54883b48ba68d07ea13b687af8f076d291407668d07e4aff349e241d9aa85ece12241da639685971a241d8e5bd46ce61352460eda1a48d278b32cb2923076d13b309871e501fb42d5c3d9a453cb03b68597332319c0255ffc60c92581dd8ba6070630923bd90cc09a2ed412ae4c387344bb9e5d3919349160eed8e0763ab73004cbfd8934a85088733c5a8aa8907ea17f30789076a0e07f0174f0fe60b5ee30916181d98a49e6cc32886221dda361d1a830ae49cf185c3b9c5091f300fcf0e5c1d9898cbe6e98b4f160fd31e60783f389b921c90f2e18a0707e8a1732c59a05bdffd0 (by decide +kernel)
private theorem k182 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨1032,4432406249472,1056992⟩,⟨288,1236950581248,74776⟩⟩ := detected 39 70368744176320 _ 0x48603b4c883b2c603b6859a4916e71724b8aa3848732cf78c254d1860b07679b75061a120fd62640399c3d4070f0e699772c99b202bc6aa624803b44b03b38aab07f4cd03b2c325a71207ec9234401f964ccc66e7f371c396342c307122bcf268c4c1d8e50bb8f53122c39b05ccc122c383f609279a163bcc54e8902c9250783b3031e722a65c1f8c4c1da8504a78b3705ac24a78fb4132799c042bfecd (by decide +kernel)
private theorem k179 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨288,1236950581248,74776⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k180
  · exact fun _ => k181
  · exact fun _ => k182
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k170 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k171
  · exact fun _ => k175
  · exact fun _ => k179
private theorem k147 : Impossible ⟨⟨18,19791209299968,300⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k148
  · exact fun _ => k158
  · exact fun _ => k170
private theorem k186 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨132,9070970929152,16946⟩,⟨56,7696581394432,1990⟩,⟨0,0,0⟩⟩ := detected 39 70368744177408 _ 0x3880903b3e8c3bb07501c07ec133388a92c8bb3cb300f5c0f720c2c3857a4aacb26681d9c99343dae44ca6b163c1db845306161c2bd2546a0e4c1a9c39b85060d0ee9112c1dcb73680d34b041583f9840c164d1de90d2c3c1db05c8951569a63169ca4381db26881815e7aaf500487ff9468583b28e140e6301db028e077649a240281da85ad01e841db440c1155342dcc18b01fca74664783b785160e6a8c3a301d9e58b5aef9d2187088c4a0f6a105a18503ba644d59631897098f34aa99c04e9fec62c2b8e4f302cd21c60e134b24e80f28381fa64dca18ae4880eb2481586a587f506940ee50f5b26b82cba70b750aa6732cba2032bffc8209c1dcad0401dac9831643fb880c0e2c38d22cbe401daa601fba4154c83f74992356742b203181985900e708c076b8c4e342cd97cea1055180fdd265c69c15ea2a33c90d340ed91cae1fcf24ca2ce8735100f3c681a07688b565016743bb44168a83b4c9d9c69453c80f752779830f171e3c68733898b541669317280733ff900807fec9 (by decide +kernel)
private theorem k187 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨132,9070970929152,16946⟩,⟨24,6597069766656,454⟩,⟨32,1099511627776,1024⟩⟩ := detected 39 70368744177408 _ 0x414c4190eea0e1c281d90b24fcb1e2ca83f78703f5c72b87b357ba471348190eea25085c282dcf1a481da65c583b487d949ed8bde352101428ac4c5bb460a27a40f339cfa23d712d20e279416e9931a3d2c7788100ecb57209664a0ef3557a42068807e993728042ffd9830a0c076f9207682c0b60223148959e54c13524f25e50b4f183c3ba2408aa07b355790212d614c62420b83bd1523a652d20912f2a2f9c0369ffc88b076c8c28401d9a2ca0734880b200fd55d226cb121cea0e62e78c55535418a61ecd1c8dc81c455cb110e681056220fcd27679a1640b1a0ee70d07ea2673329940413fec9 (by decide +kernel)
private theorem k185 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨132,9070970929152,16946⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k186
  · exact fun _ => k187
private theorem k189 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4100,8804682956800,16794706⟩,⟨24,6597069766656,454⟩,⟨128,274877906944,16384⟩⟩ := detected 39 70368744173344 _ 0x11540a0fd922a41fcd2645505b915012346a8a90bf2d159425809150e6c092c445794281fa82561285d9b28cf3860283f594925203b2c5aba88bf34983f285a289076517206ad4d4640f22201da84565145fbc4042c07b5c8a9ab88076914207bc90a40a83f202930e68915e4d501fe93af2c2a58d160fde0a0fd0542e921fd21eb490507873244b12c941e69b2f479394047dffce (by decide +kernel)
private theorem k190 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨4120,6605659701248,16876486⟩,⟨128,274877906944,16384⟩⟩ := detected 39 70368744173344 _ 0x132c381d96141f94146a70b0765173606974f1a5c3baa7c1d8a9ac69f1e9c14a0732cf1a235606a887b4c51107628a07e5856251140ed81e6cd744b461583da694281f969fce010dff640e54260ed92cc4b42ed138581da4441d8e07ed24b14883b3c691460edd2e14903b70b8d2d6b051a1cce8a6500ae7fb244ad8a07ed2f8907e88b510f6289450a0ed8120fd2120fd157668b122c1dc224d07320d080ee88d0a64983f292049e74ac79c5158983b153440946152075ba241d9c9534683f58705580f6527744494320ed1145bcf0119ff6058bfed0 (by decide +kernel)
private theorem k191 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨4224,283467841536,17317984⟩⟩ := detected 39 70368744173344 _ 0x72e1507ed0b07e48907eb8b525317680f32581fa64dc70d076aab13f44eae18076716260ed21fe58e5c2c0fd2276812161dc9ae650a5654140fd5162439a62958a03f6092a07f5d1fa0414898b07649773b958b53240fc922921fcf120fce2eaaa44498732cdba05471307692b1772908b076e8b07e48e221cd52aa2ac2fd37e6294924503b604920ee71055ea00ea7ff20b910764880768094d0fe24b1c1e1cd22d6a08572c4928783b244a6a8ab0fb41b7a63d01c2eb81eca2028c9c2e403ba869cd1296a29e2c1db04049255304c91a8e7c80105ff644903b50c13288892e0ef4042991120fd22ee58846ae201fa450583f4c42f132e0fd04b3668ca72804ffff9c071bfec5 (by decide +kernel)
private theorem k188 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨128,274877906944,16384⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k189
  · exact fun _ => k190
  · exact fun _ => k191
private theorem k184 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k185
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k188
private theorem k194 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨196,9620726743040,29498⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := detected 39 70368744177184 _ 0x16301dac4c1d9a5079e1a814c3db46bd1185568c170ee99af286ae0f07708b5c282cd814703bb260a07342338f2c641fbc401daa2954b0b35d97a4858080c076c14076e0f18bc74a17156aada2328b84cd0ef58a2a8c5f0f6c9c3e0eda1fe88b2a64983f68b79444997156861b34065ffd8a3caa699320fcc2868a03f309b94293c53087b14603b6029c0e6a3372cb0d140ed4185ad0161482007e98b2c3457b4401da2d6d2019dff630283b70d03b80b180eef933444559e15852d30618162ad9140ed5da43100b07e28f2458eda02ce0c180fcf32483bac99cd018dff6722380ee42e48e83f40eb2a122883997b69291200ee3160ed63c3d00ab69919c48727b29f66322ccd03f78916076ea007e681fbc93d020c26859a3b0ca34c0d0681db0701da045398b4a160ede46487170e6891076b1b076d42350ba5101e1cce2c0edb1c2968b8eb7c820340ed32e5ad238bc68c0eb287c1d9c381dc648d87359287221c0ed63a5bd09cec80c3fff30624202d5c3fb460b0c076d132de50b5c1ec21ed91c841db2964ecc67e975f14c105224283ba2758171607db428f0b0769289733a919a0c55fec9 (by decide +kernel)
private theorem k195 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨128,274877906944,16384⟩⟩ := detected 39 70368744177184 _ 0x34281da63161685f9e4ce03b3901371834c03f4568bbae50783b6c683b5ce03b393fa43d1529306934c0f6d94245558c3846d718a26ca0777d34d99d90c6a9ab14a81edc308039be8cd1315eb0a28b445683dae6ccf222870a076e111c5c57a6a7cc0126ff65923638a1707e58b14641d9c4dc5ab1207652e17f4cc96160fce2458987324ba1fd42c5c583b4c999b3ac5145c1dc660d83b58a83b3ca16140edf28154c3da48dcb0a752cb9a0e6a1af37e99804bdffc91274a03b44d1507ec8e14281d8a54b59a2459b122c3b9a14b270b3516da6144b40a3c144873682890e698e076a09365878e32c28a1258d11f376d9803b7fec2a2160ecc16697859be50887348503f24522a6248b26e79322296860b0ee91e35828b340fd32265312c7ba429739c02ebfed0 (by decide +kernel)
private theorem k193 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k194
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k195
private theorem k197 : Impossible ⟨⟨4098,17600775979008,16787524⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744173216 _ 0x6511907eb1e280eda264cce2064d03b54999428a93076f13348f9a076c96076a923e648f4e120ed527689407e394525120a42859927dc50a401da268b07354b85076d0ff3ca110a0fcf6047365028af417385403d30734080f076a8fb59779c0287ffcb0a9448283f5028f0ee98a2c1c1f96693cd5b62428707eb21076e07490a292c3fac6cd4856a8094ffb2014385076513221cd2142488ab2c295470a0ed70aa21edb0a6c3bacdbc5ab9107ec8f44a42ddc223c1daaa84eca148a4c5930e6a1af43319c4d545850eef07160ed51f6511076b92160ec70eae1edd3feb637680a7bfdb02d512899d0ee7052c1cdc1c8ca1a0e67a51ab64aae0f16e3924b380fe01e5dc930acae28596076394520f67aeb448a28707670e4b160fd12769112c1c587324b5953bd0021dff614d1d2629403fac3ce1157140fd01e6ace12281dac5c796f2c49c28241fa4a62cf38e0229fecd (by decide +kernel)
private theorem k198 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨4120,6605659701248,16876486⟩,⟨256,137438953472,65552⟩⟩ := detected 39 70368744173216 _ 0xac214d07328522ab0bb4852a11076d132ee58b5d329c29343da27cd7162c1db0481db8782a26316ee8d45384ca87350d59c4d149258f3476b922d5949389950ee6854658707348b5b22d5c583b3514bd97450a5c3b945cd11c5c903b35142a587b453b9202a9ffc72eac9a38283b1c703f285152c9a3bd90a5c903b243ac053a5091aa281f9ae6d10100ff6789140ed43414503b247d96641dae44503b247d9e2d5cd83b2869b4516e4a771c2a989521eeb092ea61d283fa258887749558a22a4601d9a141d921d34283f4468a0e64a333e759c0475ffd0 (by decide +kernel)
private theorem k199 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨4352,146028888064,17891408⟩⟩ := detected 39 70368744173216 _ 0x2c483b582a558166d1a2a44912510f659e3385aa87f3458b076c8b5d0f64895a360ed52768bbb406ac8b2a0ed21a7429d0e6916b24bab17580f6d0e4b5f591fe6a2b3bdee50e4d4b512cba1ed916ac65743dbc5fd812a4962edf129496281da2141db24058a1239252c5d9a89d59c6d80aa7fb1c3a80e0ed75d2a1d84aa28f7245311a0e3ad114c2d6281daa647073604955d223bd77ce78e160ec7141c90735448a076a851c1ccf3eeb8707eb567400773fd8e4a2029403fa2248090eed193a701f942428a3a38ce53e399200ec91444b79a40ca88b3540497fda624483b7489b076c8fb1e0ed52ea248505321dcd3ce39d242448f0ee5873aaa2cd75bed095314343bb25dd60e4498b0e6b13161cca268eb42c7ba4f6c5a7a32e0ed64a36b21eda26b2a4b4249b8a2cb0a0769092d66895a0a483baa241d9a5564685141dd235e7c671c05a3fd9c06d1ffc2850763ac4e0e2c583b4899870a0ecb635112a21ed74f6b090a0edd120ed2376e07322c1da41d383fac8ce0221c1d92152da45dce9e1d843db61d2488707e91776848b07690ff7b79d01c891076b075f165477a4a9ca1244783f2c383b5c883f583850765892e1dce3e6552b6070f1c0fd90a0fca242cb03f3c9b8d573c0fd2140fc53fe4870a141f9e5cb5b01d14b8b3440493fda0095bffd4 (by decide +kernel)
private theorem k196 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨256,137438953472,65552⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k197
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k198
  · exact fun _ => k199
private theorem k192 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k193
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k196
private theorem k202 : Impossible ⟨⟨130,17867063951360,16708⟩,⟨260,8933531975680,66642⟩,⟨24,6597069766656,454⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744177184 _ 0x589120fd53a352c883f5c9d9e8d45155c5ae87f3cfda014283b7558d9012be241db2a45fdc123c399b28cc188a781fba5c1da03160583f449da655314d2c6258f1662a333739a81550983f34903f5c595160fc926e78d4b220fc927eb114d204ca87358483b2c483b1595980249fece16ae6ca8731e0ed112aa1fd82a495c783b44b99c1538c2487b44bfa84c8ac0f570f671407e58e514f17e48b531e24399a5cc5b5638e83b6d0258d2a1cd11a2ca144b0fe8ab9eb3e6f98396c28522aa2cd3168aa62ecc65e80160fff249a481fae4cb03b3c913344683f389191e0ed0265ac6aea71707e892221ccf4ee6052cae5c1da830d5925c88f076e0507e80f076b0f2e4457a85c88907e60d07e809076b2b338616180ece0a401d9e2499a2bbc052fff96057ffeca (by decide +kernel)
private theorem k203 : Impossible ⟨⟨130,17867063951360,16708⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨320,687194767360,86044⟩⟩ := detected 39 70368744177184 _ 0x2e3c5890762468734c28d260ed6260eda3ef01749123c39a45dd82cc09a581d922c7a68507ea13b0ac42478eb465bb89c503b8450f0ee289450ff014161dcd0aa4a82fd3a5e8112c4c1d94441d8a3d4c3f96ae5c503b54283b34df935dcc1a9eae2c1dc64c1da2350a98b72448b4f53512669175a4b1e3cd01e2480907e689520fe5a6b3062a120a0ec912241d98a64fcb205c3ba30ac7aba2a49818aaa63dd0123d148299707e89eb4a739404dfffce (by decide +kernel)
private theorem k201 : Impossible ⟨⟨130,17867063951360,16708⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k202
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k203
private theorem k205 : Impossible ⟨⟨514,17660905521152,263428⟩,⟨132,9070970929152,16946⟩,⟨24,6597069766656,454⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176928 _ 0xd40501fb24ca2e07b309ac87b4859d5926a84bc51c701db6715c6951d68851c70a8e765eb9e7490f076aa6a524b22cc51ca42c1fa62c1d9a7ecca5e80f1e0ee52cb01fd23695703d9a8164a8c161ccf169e4c5b8ab8d42434583b3c999c0215feca169a4d343da030a02cda1a70b9707e816f3078b076caa280f07e923f286154b180fd4160ed72228787335b38a5d1a58d076c931e1dda225568283f34c03f2cfd984c283b2c7da4154c5a80f728040fff9c050fffc8 (by decide +kernel)
private theorem k206 : Impossible ⟨⟨2,17592186044416,4⟩,⟨132,9070970929152,16946⟩,⟨536,6665789243392,274918⟩,⟨64,549755813888,4104⟩⟩ := detected 39 70368744176928 _ 0x115b165c3bb4501fb03cd9807699332852913076d962eb02dd44e641014618899c0e6b92240ed12a0fcb73644883b7042b2eaf0fb4d3d9c28983b544115e0fea270f14b478a03b60703f45379758cd14b4381fa62c5ad1316641407e918380ed5574a4e3766daf14926aaa230a22dd416ba4934992b3c783f407aa171ab81fd21a0fd04e640783b50583f34aa8931a0ecb5036e93f7204173c68794320ecd2692ca2690a8594d485d9620690076a0b07e99f72a3b8a04dbffcc (by decide +kernel)
private theorem k207 : Impossible ⟨⟨2,17592186044416,4⟩,⟨132,9070970929152,16946⟩,⟨24,6597069766656,454⟩,⟨576,618475290624,299016⟩⟩ := detected 39 70368744176928 _ 0x20ae481db8455c3f9430611532e583ba46bcb2c8a241cd01e6bd420bcac449280b3353c59624581f9a5bc616323c1dae40d3a986c522a4b230e07314b140e68155326283ba428a07715379f67c80a28503b402940ee88d324442807f28d596309a50c07ed0d263c1f944dc80a941ed185690090ffb225d545850eeb0a07668b32341da4481fac7cc8167944583f4c428a9aa0ff485a505076993f325b9e0287fece (by decide +kernel)
private theorem k204 : Impossible ⟨⟨2,17592186044416,4⟩,⟨132,9070970929152,16946⟩,⟨24,6597069766656,454⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k205
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k206
  · exact fun _ => k207
private theorem k209 : Impossible ⟨⟨4098,17600775979008,16787524⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨192,824633720832,28682⟩⟩ := detected 39 70368744173344 _ 0x854a69e3c1fa0716cf8b71e0ed43668403b509ba24c983b4041010a82dc94de2855b2a3d503f8f2aa62dd6104d3c599c505228e4f532d68de3105c1dacbc501fb6201f9eafd238781da4281dac2841e2638e20a0ed414ac1fd02c0edb14c4a8281fa0141f9014d141239d674e7809cffb2c4ae318f520f69854f5217700524241d962088776115b4593c403f4d4548df9c8841207699634a62cdc26983b9e7164405101dcb35e8d9314397c9181e8a485b96254ba0043bffcd (by decide +kernel)
private theorem k210 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4100,8804682956800,16794706⟩,⟨24,6597069766656,454⟩,⟨192,824633720832,28682⟩⟩ := detected 39 70368744173344 _ 0x44883b78903b6d8c50b141cc2ac9307f113b50583f58583b2428a076f05076909520f6c054a0a0fd4276ac7f20a10280fd15310921fc51028b110e6c960769a2b48294207839b81589588a02659d96a65808fffb3c412076a1c1e8a1ec910a49e401da25fd82a3c1da43c1db821249a78f3419b95fbcd1e9d0884d0fe989281dd21a70403f7499d322bcf4c664403b34993740408076e8d5a4817e488241cd366e29a5c10603996641fa814283b3c289262bde456910a36893513a0fd01a4439a415443d922490772e15940547ffce (by decide +kernel)
private theorem k211 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨4120,6605659701248,16876486⟩,⟨192,824633720832,28682⟩⟩ := detected 39 70368744173344 _ 0x16160ed94d160fc93058583b2899904c283b28283b58c2b960a1cd52ee43b3442950768960765052c9a58587744d792fbcf0a24c08120edf126450af4490b076c8ff3c583b3451a54b024d03b853c29a4916e88d3261212c97a543ce0154ffe1450507668b143439ae54283b7c70d510f69237602a707b1e652c5bac3d593944b03b2c703f293f902d583d9202c9ffd0 (by decide +kernel)
private theorem k208 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨192,824633720832,28682⟩⟩ := by
  apply branchImp _ 12 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k209
  · exact fun _ => k210
  · exact fun _ => k211
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k200 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨64,549755813888,4104⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k201
  · exact fun _ => k204
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k208
private theorem k183 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨24,6597069766656,454⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k184
  · exact fun _ => k192
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k200
private theorem k214 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨36,9895604649984,1178⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := detected 40 70368744177536 _ 0x9300ed21848c03b587f9e80b07350927a88bf289ac8d4f0f688907650d3e0ec91ea85dd086e58f53140fd9146480ab3050f120fd720303ba28bd4182c1da24078735089418923aca6c6680907fb206a997510f679d3a0ecd4f276513200ecf163c68f076593329779058b03b2852b07f3cba98b2c2d68599a7bd08de4895d2c501da634c9615e50d3a4c883f28b5903cca489076697743479804abffc4125e2e781fa23ca1c180fd32d6488125d304a887b4cf59a21694550783f30d2b0f100ecc2ee524bf724593c7960ee89ab40c1207678807699807660c530f6b0956209e1ed21e583bb0301d9acdd1e6658143fff38eb39b240ed7100fcd1c2cb2707f02d973447201a44c83f252c483b2151a82d5c583f34783b2042caba68ff24c121e964cc87724f1a979cc1e381d96601fa86cb921e0fce2d688b2e3c1fa44ccd225c1d9a3c99903ca9307692b9507e6a372404ebfd8d5b52180fd11a44c03b249ba8310ae290f33c8ac87b205de340911077227ac2a114f0feb0f1e0ed71a925dd0102c1db4a83ca0734ca03f257998254c603f4082907f6459232453477a83c629ac920767995c2e2dd45664753380803ff940c03fec7 (by decide +kernel)
private theorem k215 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨40,5497558138880,1348⟩,⟨16,2199023255552,260⟩⟩ := detected 40 70368744177536 _ 0xd0e1c1faa24987344689471a0ece2e6b1f1e9245643da66dc90e1a44e8735c8a3aa0bb5573962d753c683f6ce0e4f1e0fdb2e639449262cd126241d9e8e6478733919add8d0162c1db080b87764ca4a68bb508ae24ac8d361dd33ee70b240ed31f6798575a491ea61ed02c4c78af45978e02b7fec6ac91241dd3264c1da23fc720445930e6c870767a2b3ad1986cba8974f0f6a8d07e4894d1e543bae5dcc1c80c0c220ecf2a30983f5134bb92e6c71c30a83b3ca11076c8fb4c8925316e387180ed71fe4d6b2c78d0765871a4c783f2c99a4354c3ae87b5d2cdd9c34783b647f8b552a0ece1a961ed1220fc75f648d52402c1db03492c8b33c8970ee3ba7300713ffa00769feca2e5499a076c95341cd226ae493c3daa5fc91a341d926899a05c82e14520f6341fb42d483da2d0cc22a09eb23c1d963d78a971de932b286991a0fc93e241da63ed2120eda2280783b5c9954f1a2dc954e80f3a3c1f963d343f92341da0a850d97220fcd49360ecf16a9d2cb6500d7fff1ce91204439a8349077708268f180ed4166aca14b2341fa42ca26aa8bf44a920e6ded318541da6281f9a313554d03f4c89b32dfb8e3c783b309933240763fd91140ed81a0fd71ea6541f9634bb9229352d12587f5499f71c9a6ac251307e59bb30511076b8ff4004f7fd9c0da7fec8 (by decide +kernel)
private theorem k217 : Impossible ⟨⟨578,18210661335040,300460⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨48,3298534883328,1798⟩⟩ := detected 39 70368744177024 _ 0x202d506ac07f30c83b3862c8b34a84ad2182c5960e6e290d552c964c95a8d7cf165870e540f691af205a896160ed424902d68403b589d9a21486ab0f73c88f076d2a0f2c1ccd280ecb280ece76660095fff1caad16501a9c405ba8453538583b40bd9e4964903b507ab87b451d8e390a91d22a01fd50e64703f409b963934d03b64817752cd980343feca (by decide +kernel)
private theorem k218 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨516,8864812498944,264338⟩,⟨8,4398046511104,64⟩,⟨48,3298534883328,1798⟩⟩ := detected 39 70368744177024 _ 0x68f188839a6441da434b0f329a1ecbdae5c683b88e131e5c1d9ca4a8c82ca2701fb0a89a34998591de70f220ec8846810581aaa1ecc407039a23d4135387fa4301d912ccb1aa2681f9e45483f9c3888f15680f1e0ed41f660f5253260fd0260fce47647af2902c0f221dd634341daeb04fd3207d4c92d07f38783f513b903d484130eec288d2ca4a83cce20747111cb01ed63ce6597287ab1707e6ac14200ed81fe6111aa82dca3844b0af38e8f076b8fb23739604ebffc7 (by decide +kernel)
private theorem k219 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨520,4466765987840,266304⟩,⟨48,3298534883328,1798⟩⟩ := detected 39 70368744177024 _ 0xd2e4c1d8ea04c683b5c593748a9d202bce1a8e48683b5c78d07698ff2c6a39916ea42f1c58883f80683f4879d24341dae5bd42cb02c383f383a9ae0bb4959a1c7c81ea0bca4441fb03d35505d9c652c683b3960683b4d1d8f6fca1ab4a6447195416e50c0f16348fa42cc1807670d1a0ec65b4a1ca1a51011260fcf34680f1640903f28583b44599140ed226e73e31c48703f4c9279816650b0768b2f20ca50a0767299f283457a420983b41d38e0537ffcc (by decide +kernel)
private theorem k216 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨48,3298534883328,1798⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k217
  · exact fun _ => k218
  · exact fun _ => k219
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k213 : Impossible ⟨⟨66,18141941858304,4268⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := by
  apply branchImp _ 5 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k214
  · exact fun _ => k215
  · exact fun _ => k216
private theorem k222 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨580,9414568312832,301466⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := detected 39 70368744176800 _ 0x45156c28f0e6b850767145962176905564c1c343bae4500733d57a6457c6934d0f690f226c57965d38683f154cbf98528fa044c2b22962e8a2cd00aa8ac2ece26a014807364b9a558c62d121a1cd6260ecb3e141d983558b99e5c58c07678c4b1eae3cc52cae3059a8f9ce0112ffe50a1a341fa6158c3fa03558883b689f9c44503b614d58bf9e15495550c83b44a191a2aca0a141dba389ba729cc26581daea834b877307ab8c076a0f261ccd4662964c0fe8101e4490c0eee1807668d07eb3233804cbff96056dffc7 (by decide +kernel)
private theorem k223 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨68,9345848836096,4378⟩,⟨520,4466765987840,266304⟩,⟨16,2199023255552,260⟩⟩ := detected 39 70368744176800 _ 0x1b229e5470735934c8a1c2bc50aac2940733c79807688ff357b8e2948883f1c3a907f58b03f357d961d74283b686854b0f6b130e0ecd5a27694335078e076a0e07e58f16281f8a64b59a07e892514b17e38f4e0f66e7b1e141d96141f9c3450507658fb586aa0f161cd6160fce34343994cad2e4680f55304853093166d0b52140fd1276716160ec5243c3ba6293d445db2cdcd0aa8541d9a14a0772c2a687f4d9b8e1489707ec8707669945160fc727e707076b175a1c0ecd2a343b8e4c88d0e0fce2de542348048ffda0055dffcc (by decide +kernel)
private theorem k224 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨68,9345848836096,4378⟩,⟨8,4398046511104,64⟩,⟨528,2267742732288,270628⟩⟩ := detected 39 70368744176800 _ 0x1455240ed1245439a02d483d94494c7af07b445aaa7ae0fb697d9c3944ba987b5452a8b243ad05de3a95b16b83cc07738ca79216481f946ac783628f0e0ecb661ea81fe0145c3ba6291d605faa485070762933431798156c98b4f0f6b8f07e61430aea48a2d7c3fa67ed01c9ea8985d383fa47ec58e52200fd32ee517286c90c4f0fe99014a61ecb63e380d17ff2890383b58e0728c2be3ce02c0fc50e14603f7ca930e6b22b38f2a95076d28a9a05b5647264dce6e690707650b52300fda2250aa0282cc87368d39468503b51646135a166927714505076a0ff1c0427ffa00517ffcd (by decide +kernel)
private theorem k221 : Impossible ⟨⟨258,17729624997888,66196⟩,⟨68,9345848836096,4378⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k222
  · exact fun _ => k223
  · exact fun _ => k224
private theorem k226 : Impossible ⟨⟨2050,17609365913600,4199428⟩,⟨68,9345848836096,4378⟩,⟨264,4535485464576,67696⟩,⟨16,2199023255552,260⟩⟩ := detected 39 70368744175264 _ 0x2c641da43d403f8e60787314283f7c922a68bb4ca96226439a645683d9e9ac90e44983b64483b3c483f68783b59bba8147ae154c0fdf1a14283b347f92347877506ad0e07e7870a9a141fa84fd266eb00817fb1c1d3c383b7cd0e0ee985309a645b92a906ca1aa6341fa435383d8e1a0ed8364cd628601dac9c3c687349198e6148783b78383f4ca12220ecf3c4cce1aa88c79b4e16689eb5b2f941c98a1a6038ab3c512471a2839926bd181e2911a341fba587050e638707e90526aa342ab93166ca272ae7a0060fffcc (by decide +kernel)
private theorem k227 : Impossible ⟨⟨2,17592186044416,4⟩,⟨2116,9363028705280,4338490⟩,⟨264,4535485464576,67696⟩,⟨16,2199023255552,260⟩⟩ := detected 39 70368744175264 _ 0x1c903b6079407ed0e1c0ed42a945cd60eaaa81d403fb46fc90e58383b4901307e7982c1dd52a483ba107cc38b45070776c62d07b54383b299b9a3cb970771874f0f67192a4ca83b68dac87b51391f9438a2519540f691b33469d0e0ed5143d745ba064995521e543ba0947bcea26480d37fb4a481da624d0733c5190e6b1207ea1f4e1a982548b5a166d10e9eb238a87744992182bd01cbaa035503a91af28b951a28e8734944f393dfc5 (by decide +kernel)
private theorem k228 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨264,4535485464576,67696⟩,⟨2064,2216203124736,4227460⟩⟩ := detected 39 70368744175264 _ 0x7320e076e268e3a14579815383da22581105510f699b75c295220fdc2ea4aa607b9a153924283b604a887f5d3f996bc7141c1da8241f8a24a073587070a0fc91cbeb02fcc4eea924e0a0eca149c1ec71caa8a9a281fa86fc98f6880aaffb3c2aba6261ddd1a0fc7121c399c1cb8735468907691d4e0fe7891c48283b34b78efac72e8707ea990e9ea83dd7120ecc6e65090e241fb21c78774839e0a0ed926e511249214507334497120fc526e7b633be7ac052bffc992076b9807679d2a1dca1ac66c5b8a140ed44f320fde1ab01ed35feb1514281fb624a0773d178e4554a83f50720342bca143924c0ef3491707651414a8a22fcf4ee3ed3143a68707672ea487590fea89120ecf123c3b94ac8dd426ac9e455868b328a8e0ee38707ea3af1404d3ff9806fbffd0 (by decide +kernel)
private theorem k225 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨264,4535485464576,67696⟩,⟨16,2199023255552,260⟩⟩ := by
  apply branchImp _ 11 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k226
  · exact fun _ => k227
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k228
private theorem k220 : Impossible ⟨⟨2,17592186044416,4⟩,⟨68,9345848836096,4378⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := by
  apply branchImp _ 8 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k221
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k225
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k231 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨516,8864812498944,264338⟩,⟨8,4398046511104,64⟩,⟨80,2748779069440,5388⟩⟩ := detected 39 70368744176032 _ 0x54b2a0c560f668c5c0f688518ac2dd220b0141faaac44803b607f9abfc70ea2441fa0341da415443dacbfc6afa8160aa044b0ef4868d076b9126ea41f38b0d180fd00a581d9c30b0e15e935b20819320fcf1e7c68ab58d973238783f48d3983950a9b0eeb0f540fe60c07e8b372062d9b07679410a81ed21a341dac20daa07b3d199d4ac50aac38783b44b98e03fbffcb (by decide +kernel)
private theorem k232 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨4,8796093022208,18⟩,⟨520,4466765987840,266304⟩,⟨80,2748779069440,5388⟩⟩ := detected 39 70368744176032 _ 0x759300fcf32a0741fa44ed11c401da26038e0e1ccd4c62900e381d9e1c1d8a1d213c28f761b5ac1508f200fce1c8a1ecd2aa01c1d9e9c5ec81e1438d0e680707640d076d2eb6078d222ad40121ff61d382920a0fc822a07438eb4c42808076913f5842807b36ed967d54e05076390260ed61f668538141dac4c1faa511796216d58383f2c4054716e6ab33c7a89007e39107690507e585221cd476ec05532234883f5ce03b487875116e597221cd42c8e401d9a15443fae969efb79c0541ffcc (by decide +kernel)
private theorem k233 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨592,2817498546176,308524⟩⟩ := detected 39 70368744176032 _ 0x4c703b70396325073a01d44b8b73cba88f07e713b30b1942301da2301da81ca1a280ecf2d6841f3478e260ed52a0fcb286c3b9a581da02c583b64aaa07f3cfd8e3d30983f5d2c3a81f3480453fd8e5718441fb434883b3c62b911a3c1da86bd02e8e3868734461907678fb517b960205ffc826381db84565505fa05d443f9e4cca7912e1dd44e3d661b59511c1c39a81d583d962d503f9eedc7910e0ed60e9e1fd4229e3c1fb4a45ed086e68b160ecf4753403c1d9c3cc8735c8992e0fc70e0ecb3ee687532e641f9a30c87740d1d07660726ea423480547fd90067fffc5 (by decide +kernel)
private theorem k230 : Impossible ⟨⟨1026,17626545782784,1051172⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨80,2748779069440,5388⟩⟩ := by
  apply branchImp _ 9 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k231
  · exact fun _ => k232
  · exact fun _ => k233
private theorem k234 : Impossible ⟨⟨2,17592186044416,4⟩,⟨1028,8830452760576,1052978⟩,⟨8,4398046511104,64⟩,⟨80,2748779069440,5388⟩⟩ := detected 40 70368744176544 _ 0x5620a0fd6220fcb120eda2288703b249ba03c809571c2d2459a288c73260703b2d1471a0ee896206c710242ad13be48b241cc7b8e38883b1c383b5c72d0f16e4895d512e3dcb8d668f0a0ec7363839962cc22a88b301dc73de6872c1c1f969c154c38b7344a6a58bb69f5a00235ffd438a05c1fa434d0d076b93744825ad0b5a3c2cd1200fcd56e78f1c0ed52e0fcd226870ab41778e44795076d1907e8114b26a01ece2e6ccd85628530b4341f9e38c03b587da63d48803b615882b87f393f963560703b2c28e07678ff4d5d8e024dfec90310ffe6094f4b162439a4352c3dac2c683b2548d83f1a0fd1516c0d534917670d07ed1d584955120fcb3768092c0ecb0e9aac2ed112a41ce877349953cec8e1c0ee13a1d583f928dcfeb6a0759200edb1e4839be35603fa68d35486ad1016ea9f3245a6991a0ecf2eea7a7148ae181ea81fce0e393c7a807b48bf8a157082907b4c89b7243a7190e9e1ed120c638dad12f1481007628fb56719a344a709076c8707ea0e0768af72c0783fd980a85ffc8 (by decide +kernel)
private theorem k236 : Impossible ⟨⟨130,17867063951360,16708⟩,⟨4,8796093022208,18⟩,⟨1032,4432406249472,1056992⟩,⟨80,2748779069440,5388⟩⟩ := detected 39 70368744176416 _ 0xb4f4d163c3baa4c1da42d4c3db42cb83b3c7da0241fb814e8b07688957451766904b0fe7b73582920764ab0e5b2a963cd32058399aeacc1eaccab62c707374bad87b40585581c2c3bb66ad312963c92989166a895f220fcb554c3762c2b3404ebfd85160ecf260fcd169e1fdc1e9a1eda0aae9e923ed022b43ca8d0ee80b0a86cc128aa63c1da01480c07e593744290160ecd0a0fda3eec5af380707ffa839882930eee8c07682b120a541da44c81207e8a2f247111e0fc94c120fd224241da0a2b438dba91acd0a5544283f4d247a6ac2705494c36681351223c39923848e4516e6ac2b3674be99450125c3ba63ca03f3448f0ee611531ea21ed25426481da2ac4eda79c4564783f484a7ac16224ace1a74903f3888f34e6513140667ff960811ffc8 (by decide +kernel)
private theorem k237 : Impossible ⟨⟨2,17592186044416,4⟩,⟨132,9070970929152,16946⟩,⟨1032,4432406249472,1056992⟩,⟨80,2748779069440,5388⟩⟩ := detected 39 70368744176416 _ 0x9523a241d9625585883249d316241da6a44fd81e241d96253c3fb0581fb4afcc122c1d9e252c3fb240a077497b9c410270e580f688b10a0745b98241f9e2060f5a12b01fcb16646278eb39afa9f1cd2e8f160fd82640418076d1334458f220fd4482ee712530fe4e5f3490f1e3839aa35414d487d963940583b4d7069b7186478af507124b16e40f1c2090f540f668b1a4960a0e07e99af322792030bffc5 (by decide +kernel)
private theorem k238 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨1032,4432406249472,1056992⟩,⟨208,3023656976384,32014⟩⟩ := detected 39 70368744176416 _ 0x4d74a03f100fd220929eac3ed912a63cb077504125e1668aaf6090928154c3fac2580a03f489d9e14a07366319c2114703f2558bf983c805076d8f076a92449858a1b15681e3209a42a05480f6d05550fe7abb3bcf962c41307ee173a1cd00a4039924d1560483f20bf91201dd62640e27ab11341ccb44e7083a9eb8211448b7682a80507e893f5c80f076f0b107455b82482e1e1d68b9f600407fd980469fecd (by decide +kernel)
private theorem k235 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨1032,4432406249472,1056992⟩,⟨80,2748779069440,5388⟩⟩ := by
  apply branchImp _ 7 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k236
  · exact fun _ => k237
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k238
private theorem k229 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨80,2748779069440,5388⟩⟩ := by
  apply branchImp _ 10 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k230
  · exact fun _ => k234
  · exact fun _ => k235
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
private theorem k212 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨16,2199023255552,260⟩⟩ := by
  apply branchImp _ 6 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k213
  · exact fun _ => k220
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k229
private theorem k146 : Impossible ⟨⟨2,17592186044416,4⟩,⟨4,8796093022208,18⟩,⟨8,4398046511104,64⟩,⟨0,0,0⟩⟩ := by
  apply branchImp _ 4 (by decide) (by decide)
  intro c
  fin_cases c
  · exact fun _ => k147
  · exact fun e => False.elim (Bool.noConfusion (show true=false from e))
  · exact fun _ => k183
  · exact fun _ => k212
end SchurMasks
open SchurMasks
theorem Bounds.schur_4 : Bounds.schur_4.Statement := by
  intro c
  by_contra none
  have diff (x y : Nat) (p : 0 < x) (q : 0 < y) (l : x+y ≤ 45) : ¬(c x=c y ∧ c (x+y)=c x) := by
    rintro ⟨same,eq⟩
    exact none ⟨x,y,p,q,l,same,eq⟩
  have ok : feasible (c 1) (c 2) (c 3) (c 4) (c 5) := by
    refine ⟨fun t => diff 1 1 (by decide) (by decide) (by decide) ⟨rfl,t.symm⟩,
      fun t => diff 2 2 (by decide) (by decide) (by decide) ⟨rfl,t.symm⟩,?_,?_,?_⟩
    · exact diff 1 3 (by decide) (by decide) (by decide)
    · exact diff 1 4 (by decide) (by decide) (by decide)
    · exact diff 2 3 (by decide) (by decide) (by decide)
  obtain ⟨e,one,two,alternatives⟩ := canon _ _ _ _ _ ok
  let f (i : Nat) := e (c i)
  have no : ¬ HasMonoSum 4 45 f := by
    rintro ⟨x,y,p,q,l,f1,f2⟩
    exact none ⟨x,y,p,q,l,e.injective f1,e.injective f2⟩
  have h1 := goodNext f no zero (initial _) 1 (by decide) (by decide)
  have h2 := goodNext f no _ h1 2 (by decide) (by decide)
  have h3 := goodNext f no _ h2 3 (by decide) (by decide)
  have h4 := goodNext f no _ h3 4 (by decide) (by decide)
  have h5 := goodNext f no _ h4 5 (by decide) (by decide)
  change good f (add (add (add zero (e (c 1)) 1) (e (c 2)) 2) (e (c 3)) 3) at h3
  change good f (add (add (add (add zero (e (c 1)) 1) (e (c 2)) 2) (e (c 3)) 3) (e (c 4)) 4) at h4
  change good f (add (add (add (add (add zero (e (c 1)) 1) (e (c 2)) 2) (e (c 3)) 3) (e (c 4)) 4) (e (c 5)) 5) at h5
  rw [one,two] at h3 h4 h5
  rcases alternatives with ⟨c0,d2⟩ | ⟨c1,d0,e2⟩ | ⟨c1,d2⟩ | c2
  · rw [c0,d2] at h4
    exact k0 f no h4
  · rw [c1,d0,e2] at h5
    exact k99 f no h5
  · rw [c1,d2] at h4
    exact k113 f no h4
  · rw [c2] at h3
    exact k146 f no h3
