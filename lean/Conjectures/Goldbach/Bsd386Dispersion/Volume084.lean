import Conjectures.Goldbach.Bsd386Dispersion.Volume076
import Conjectures.Goldbach.Bsd386Dispersion.Volume078
import Conjectures.Goldbach.Bsd386Dispersion.Volume080
import Conjectures.Goldbach.Bsd386Dispersion.Volume081
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Gates.PrefixGate
variable {R A:Type} [CommRing R] [Spectra R] [CommRing A]
def Respects (r:A) (f:A →+ A) := ∀ x,f (r*x)=r*f x
lemma Respects.pow_mul {r:A} {f:A →+ A} (h:Respects r f)
  (k:ℕ) : ∀ x,f (r^k*x)=r^k*f x:=by
 induction k with
 | zero => simp
 | succ k ih =>
   intro x; rw [pow_succ',mul_assoc,h,ih,mul_assoc]
lemma map_p_power (f:A →+ A) (p d:ℕ) (x:A):
  f ((p:A)^d*x)=(p:A)^d*f x:=by
 rw [← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
def Descends (ρ:R →+* A) (π:R) (f:R →+ R):=
 ∃ g:A →+ A,Respects (ρ π) g ∧ ∀ x,ρ (f x)=g (ρ x)
structure Workshop (p:ℕ) (π:R) (ρ:R →+* A) where
 hp:PrimeChoice p
 pi_div:ρ π∣(p:A)
 p_div : ∃ N:ℕ,(p:A)∣ρ π^N
 p_reg:IsLeftRegular (p:A)
 low (a):Descends ρ π (lo a)
 high (l a b):Descends ρ π (up l a b)
 hear:Band → A →+ A
 respects (I):Respects (ρ π) (hear I)
 compat (I x):ρ (listen I x)=hear I (ρ x)
 reflect (I J:Band) (a:I.a=p*J.a) (b:I.b=p*J.b) (x):
  ρ π∣hear I (x^p) → ρ π∣hear J x
def Level (p:ℕ) (ρ:R →+* A) (d:ℕ) (x:R):=
 ∀ I,(p:A)^d∣ρ (listen I x)
namespace Workshop
variable {p:ℕ} {π:R} {ρ:R →+* A} (W:Workshop p π ρ)
include W in
lemma pi_reg:IsLeftRegular (ρ π):=by
 obtain ⟨c,e⟩:=W.pi_div
 intro x y h
 change (ρ π)*x=(ρ π)*y at h
 apply W.p_reg
 change (p:A)*x=(p:A)*y
 rw [e,mul_comm (ρ π) c,mul_assoc,h,mul_assoc]
include W in
lemma listen_pow (I k x):
  ρ (listen I (π^k*x))=(ρ π)^k*ρ (listen I x):=by
 rw [W.compat,map_mul,map_pow,(W.respects I).pow_mul,W.compat]
omit [Spectra R] in
lemma proj {f} (dd:Descends ρ π f) {j d:ℕ} {x}
  (hx:(p:A)^d∣(ρ π)^j*ρ x):
  (p:A)^d∣(ρ π)^j*ρ (f x):=by
 obtain ⟨g,h,e⟩:=dd
 obtain ⟨z,hz⟩:=hx
 rw [e,← h.pow_mul,hz,map_p_power]
 exact dvd_mul_right ..
def divInk (d j:ℕ):Ink R where
 holds x:=(p:A)^d∣(ρ π)^j*ρ x
 zero:=by simp
 add hx hy:=by rw [map_add,mul_add]; exact dvd_add hx hy
 neg hx:=by rw [map_neg,mul_neg]; exact dvd_neg.mpr hx
 lo hx a:=proj (W.low a) hx
 up hx l a b:=proj (W.high l a b) hx
def scale (d j:ℕ):ScaleInk R where
 ink k:=W.divInk (k*d) (k*j)
 mix m n:=by
  intro x y hx hy
  change (p:A)^_∣(ρ π)^_*ρ (x*y)
  rw [map_mul,add_mul,add_mul,pow_add,pow_add,mul_mul_mul_comm ((ρ π)^_)]
  exact mul_dvd_mul hx hy
def At (d j:ℕ) (x:R):=
 ∀ I,(W.divInk d j) (listen I x)
lemma at_zero {d x}:W.At d 0 x ↔ Level p ρ d x:=by
 simp [At,divInk,Level]
lemma exists_band {h} (hp:PrimeChoice p) (hf:Fine h) (I K:Band):
  ∃ J,Spans p h I J∧K.sub J:=by
 have a:1/3≤1/(p:ℝ):=one_div_le_one_div_of_le (by linarith [hp.two]) hp.three
 let l:=(1/(p:ℝ)-1000*h)*I.a
 let r:=(1/(p:ℝ)+1000*h)*I.a
 have lp:0<l:=mul_pos (by linarith [hf.2]) I.pos
 exact ⟨⟨min l K.a,max r K.b,lt_min lp K.pos,
  lt_of_le_of_lt (min_le_right ..) (K.lt.trans_le (le_max_right ..))⟩,
  ⟨min_le_left ..,le_max_left ..⟩,min_le_right ..,le_max_right ..⟩
variable {d j:ℕ} {h:ℝ}
lemma ink_one {x} (hx:W.At d j x) (J):W.scale d j 1 (listen J x):=by
 change W.divInk (1*d) (1*j) _
 rw [one_mul,one_mul]
 exact hx J
lemma forward (hf:Fine h) {x y} (pw:Power p h x y)
  (hx:W.At d j x):
  W.At (p*d) (p*j) y:=by
 intro I
 apply Ink.by_thin _ _ hf.1
 intro K _ t
 obtain ⟨J,hj,_⟩:=exists_band W.hp hf K K
 exact pw.ink W.hp.prime.pos t hj (W.ink_one hx J)
lemma formula {x y} (pw:Power p h x y)
  (hx:W.At d j x) {I J} (t:Thin h I) (s:Spans p h I J):
  ∃ u v,(ρ π)^j*ρ (listen J x)=(p:A)^d*u ∧
   (ρ π)^(p*j)*ρ (listen I y) =
   (p:A)^(p*d)*(W.hear I (u^p)+p*v):=by
 obtain ⟨u,hu⟩:=hx J
 obtain ⟨z,⟨v,hv⟩,e⟩:=pw I t J s _ (W.ink_one hx J)
 refine ⟨u,W.hear I v,hu,?_⟩
 have a:(ρ π)^(p*j)*ρ (listen J x)^p=(p:A)^(p*d)*u^p:=by
  rw [pow_mul', ← mul_pow,hu,mul_pow, ← pow_mul']
 have b:W.hear I (p*v)=p*W.hear I v:=by simpa using map_p_power (W.hear I) p 1 v
 rw [e,W.compat,← (W.respects I).pow_mul,map_add ρ,map_pow,map_mul ρ,map_natCast,
  mul_add,a,mul_left_comm ((ρ π)^(p*j)),hv,mul_left_comm (p:A),← mul_add,
  map_p_power,map_add,b]
lemma backward [Spectral R] (hf:Fine h) {x y} (pw:Power p h x y)
  (hx:W.At d (j+1) x)
  (good : ∀ I,(p:A)^(p*d)*(ρ π)∣(ρ π)^(p*(j+1))*ρ (listen I y)):
  W.At d j x:=by
 intro K₀
 apply Ink.by_thin _ _ hf.1
 intro K _ t
 change (p:A)^d∣(ρ π)^j*_
 have pp:0<(p:ℝ):=by linarith [W.hp.two]
 let I:Band:=⟨p*K.a,p*K.b,mul_pos pp K.pos,mul_lt_mul_of_pos_left K.lt pp⟩
 have ti:Thin h I:=
  (mul_le_mul_of_nonneg_left t pp.le).trans (mul_left_comm ..).le
 obtain ⟨J,s,k⟩:=exists_band W.hp hf I K
 obtain ⟨u,v,hu,eq⟩:=W.formula pw hx ti s
 have g:=good I
 rw [eq,(W.p_reg.pow _).dvd_cancel_left] at g
 have g':(ρ π)∣W.hear I (u^p):=
  (dvd_add_left (dvd_mul_of_dvd_left W.pi_div v)).mp g
 have b:(ρ π)∣W.hear K u:=W.reflect I K rfl rfl u g'
 rw [← W.pi_reg.dvd_cancel_left,mul_comm (ρ π) ((p:A)^d),← mul_assoc,← pow_succ',
  ← listen_of_sub k x,W.compat, ← (W.respects K).pow_mul,hu,map_p_power]
 exact mul_dvd_mul (dvd_refl _) b
omit [Spectra R] in
lemma pad {a b d:ℕ} {z:A} (g:(p:A)^d∣(ρ π)^a*z) (i:Fin p)
  (h:(i.val+1)+a≤b):
  (p:A)^d*(ρ π)^(i.val+1)∣(ρ π)^b*z:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
 rw [pow_add _ _ k,pow_add _ _ a,mul_right_comm _ ((ρ π)^k),mul_assoc ((ρ π)^(i.val+1)),
  mul_comm ((p:A)^d)]
 exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) g) _
variable [Spectral R]
lemma improve (hf:Fine h) (x y:Fin p → R)
  (pw : ∀ i,Power p h (x i) (y i))
  (out:Level p ρ (p*d) (combine π y))
  (hx : ∀ i,W.At d (j+1) (x i)) (i:Fin p):
  W.At d j (x i):=by
 induction i using WellFoundedLT.induction with
 | ind i ih =>
   refine W.backward hf (pw i) (hx i) ?_
   intro I
   let den:=(p:A)^(p*d)*(ρ π)^(i.val+1)
   let term (k:Fin p):=(ρ π)^(p*(j+1))*ρ (listen I (π^k.val*y k))
   have h:den ∣ ∑ k,term k:=by
    unfold term
    rw [← Finset.mul_sum,← map_sum, ← map_sum]
    refine pad (a:=0) (by rw [pow_zero,one_mul]; exact out I) i ?_
    rw [Nat.mul_add,Nat.mul_one,Nat.add_zero]
    omega
   have less (k:Fin p) (ne:k≠i):den∣term k:=by
    unfold term
    rw [W.listen_pow,← mul_assoc,← pow_add]
    rcases lt_or_gt_of_ne ne with l|l
    · refine pad (W.forward hf (pw k) (ih k l) I) i ?_
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · refine pad (W.forward hf (pw k) (hx k) I) i ?_
      omega
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    dvd_add_left (Finset.dvd_sum (fun k hk => less k (Finset.mem_erase.mp hk).1))] at h
   unfold den term at h
   rw [W.listen_pow,mul_left_comm ((ρ π)^(p*(j+1))),pow_succ,mul_left_comm,
    (W.pi_reg.pow _).dvd_cancel_left] at h
   exact h
include W in
lemma recover:Recover p π (Level p ρ):=by
 intro h hf x y pw d out
 have get (j) (hx : ∀ i,W.At d j (x i)) : ∀ i,Level p ρ d (x i):=by
  induction j with
  | zero => exact fun i => W.at_zero.mp (hx i)
  | succ j ih => exact ih (W.improve hf x y pw out hx)
 obtain ⟨N,v⟩:=W.p_div
 refine get (N*d) ?_
 intro i I
 change (p:A)^d∣(ρ π)^(N*d)*_
 rw [pow_mul]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd v _) _
end Workshop
end BSD.H.Gates.PrefixGate
section
namespace BSD.H.Gates.PrefixGate
def cost:=4*(1+powerCost)
structure Frame where
 p:ℕ
 hp:PrimeChoice p
 N:ℝ
 huge:1000≤N
 enough:cost≤N
 B:ℝ
 ge:1≤B
 log:p=3 → Real.log B≤N
namespace Frame
variable (F:Frame) {s:ℕ}
lemma np:0<F.N:=lt_of_lt_of_le (by norm_num) F.huge
lemma bp:0<F.B:=zero_lt_one.trans_le F.ge
def width (s:ℕ):=(F.B*F.N^cost)^s/(F.N*s)^cost
@[simp] lemma width_one:F.width 1=F.B:=by
 simp [width,ne_of_gt F.np]
def M (s:ℕ):=(F.N*s/3)^4
lemma ns (hs:0<s):F.N≤F.N*s:=
 le_mul_of_one_le_right F.np.le (by exact_mod_cast hs)
lemma high (hs:0<s):(F.N*s)^3≤F.M s:=by
 have h:81≤F.N*s:=le_trans (by norm_num) (F.huge.trans (F.ns hs))
 rw [M,div_pow,pow_succ _ 3,le_div_iff₀ (by norm_num:(0:ℝ)<3^4)]
 norm_num
 exact mul_le_mul_of_nonneg_left h (pow_nonneg (F.np.le.trans (F.ns hs)) _)
lemma one:1≤F.N:=le_trans (by norm_num) F.huge
lemma n3 (hs:0<s):F.N^3≤F.M s:=
 (pow_le_pow_left₀ F.np.le (F.ns hs) _).trans (F.high hs)
lemma n (hs:0<s):F.N≤F.M s:=
 (le_self_pow₀ F.one (by decide:3≠0)).trans (F.n3 hs)
lemma mp (hs:0<s):0<F.M s:=F.np.trans_le (F.n hs)
lemma fine (hs:0<s):Fine (1/F.M s):=
 ⟨one_div_pos.mpr (F.mp hs),one_div_le_one_div_of_le (by norm_num)
  (le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) F.huge 3).trans (F.n3 hs)))⟩
lemma margin (hs:0<s):1/F.M s*s≤(1/F.N)/10000:=by
 have h:=F.huge.trans (F.ns hs)
 rw [div_mul_eq_mul_div,div_div,
  div_le_div_iff₀ (F.mp hs) (mul_pos F.np (by norm_num))]
 have a:=pow_le_pow_left₀ (by norm_num) h 2
 have k:=mul_le_mul_of_nonneg_right (le_trans (show (10000:ℝ)≤_ by norm_num) a)
  (F.np.le.trans (F.ns hs))
 linarith only [k,F.high hs]
lemma width_pos (hs:0<s):0<F.width s:=by
 have:=F.np; have:=F.bp; unfold width; positivity
lemma width_le (hs:0<s):F.width s≤(F.B*F.N^cost)^s:=by
 have:=F.np; have:=F.bp
 exact div_le_self (by positivity) (one_le_pow₀ (F.one.trans (F.ns hs)))
lemma width_log (hs:0<s) (e:F.p=3):
  Real.log (F.width s)≤F.M s:=by
 refine (Real.log_le_log (F.width_pos hs) (F.width_le hs)).trans ?_
 rw [Real.log_pow,Real.log_mul F.bp.ne' (pow_ne_zero _ F.np.ne'),Real.log_pow]
 calc
  _ ≤ s * (F.N + F.N*F.N) := mul_le_mul_of_nonneg_left (add_le_add (F.log e)
   (mul_le_mul F.enough (Real.log_le_self F.np.le) (Real.log_nonneg F.one) F.np.le))
   (by positivity)
  _=F.N*s*(1+F.N):=by ring
  _≤(F.N*s)^3:=by
   rw [pow_succ']
   exact mul_le_mul_of_nonneg_left (le_trans (by nlinarith [F.huge])
    (pow_le_pow_left₀ F.np.le (F.ns hs) _)) (F.np.le.trans (F.ns hs))
  _≤_:=F.high hs
lemma growth (hs:0<s):
  F.M s*(F.width s^F.p*F.M s^powerCost)≤F.width (F.p*s):=by
 have:=F.np; have:=F.bp; have:=F.hp.prime.pos
 rw [mul_left_comm]
 have e:F.M s*F.M s^powerCost=(F.N*s/3)^cost:=by
  rw [M,cost,pow_mul,pow_add,pow_one]
 rw [e,width,width,div_pow,div_mul_eq_mul_div,Nat.cast_mul,
  div_le_div_iff₀ (by positivity) (by positivity),
  ← pow_mul (F.B*F.N^cost),Nat.mul_comm s,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 rw [← mul_pow,pow_right_comm]
 apply pow_le_pow_left₀ (by positivity)
 calc
  _≤F.N*s/3*(F.N*(3*s)):=by gcongr; exact F.hp.three
  _=(F.N*s)^2:=by ring
  _≤_:=pow_le_pow_right₀ (F.one.trans (F.ns hs)) F.hp.prime.two_le
lemma growth_one (hs:0<s) (hw:1≤F.width s):
  1≤F.width (F.p*s):=
 le_trans (one_le_mul_of_one_le_of_one_le (F.one.trans (F.n hs))
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw)
   (one_le_pow₀ (F.one.trans (F.n hs))))) (F.growth hs)
def fee (s:ℕ):=((s:ℝ)-1)/F.N
lemma fee_ok (hs:0<s):
  F.p*(1/F.M s)≤F.fee (F.p*s)-F.p*F.fee s:=by
 have e:F.fee (F.p*s)-F.p*F.fee s=(F.p-1:ℝ)/F.N:=by
  unfold fee
  rw [Nat.cast_mul]
  ring
 rw [e, ← mul_div_assoc,mul_one,div_le_div_iff₀ (F.mp hs) F.np]
 refine le_trans ?_ (le_mul_of_one_le_left (F.mp hs).le (by linarith [F.hp.two]))
 calc
  _≤F.N^2*F.N:=
   mul_le_mul_of_nonneg_right (F.hp.three.trans (le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) F.huge 2))) F.np.le
  _≤_:=by rw [← pow_succ]; exact F.n3 hs
variable {W:Type} [CommRing W] [Shop W] {π:W}
private lemma times (hπ:Small π F.N) {y A} (hy:Small y A) (k:ℕ):
  Small (π^k*y) (F.N^k*A):=by
 induction k with
 | zero => simpa
 | succ k ih => rw [pow_succ',pow_succ',mul_assoc,mul_assoc]; exact hπ.mul ih
lemma small_combine (hs:0<s) (hπ:Small π F.N) {b:Fin F.p → W}
  (hb : ∀ i,Small (b i) (F.width s^F.p*F.M s^powerCost)):
  Small (combine π b) (F.width (F.p*s)):=by
 let A:=F.width s^F.p*F.M s^powerCost
 have ann:0≤A:=by have:=F.width_pos hs; have:=F.mp hs; unfold A; positivity
 have h (i:Fin F.p):Small (π^i.val*b i) (F.N^2*A):=by
  have three:F.p≤3:=by exact_mod_cast F.hp.three
  exact (F.times hπ (hb i) _).mono (mul_le_mul_of_nonneg_right
   (pow_le_pow_right₀ F.one (by omega)) ann)
 refine (Shop.Small.total h).mono (le_trans ?_ (F.growth hs))
 rw [Fintype.card_fin, ← mul_assoc]
 refine mul_le_mul_of_nonneg_right (le_trans ?_ (F.n3 hs)) ann
 rw [pow_succ' _ 2]
 exact mul_le_mul_of_nonneg_right
  (F.hp.three.trans (le_trans (by norm_num) F.huge)) (sq_nonneg _)
variable [Digits W]
def Can (π:W) (s:ℕ):=
 1≤F.width s ∧ ∀ (x:Fin s → W),(∀ i,Small (x i) F.B) →
  tickets.Buys (F.fee s) (fun u => ∃ y,Small y (F.width s) ∧
   ∀ t∈u,Valid F.p F.N (t π) (fun i => t (x i)) (t y))
omit [Digits W] in
lemma single:F.Can π 1:=by
 rw [Can,F.width_one]
 exact ⟨F.ge,fun x hx => .pure (by simp [fee]) ⟨_,hx 0,fun _ _ => PrefixGate.single _⟩⟩
lemma step (hn:base W≤F.N) (hπ:Small π F.N)
  (hs:0<s) (h:F.Can π s):F.Can π (F.p*s):=by
 refine ⟨F.growth_one hs h.1,?_⟩
 intro x hx
 have subs:=Ticket.Buys.several (fun i:Fin F.p =>
  h.2 (fun j:Fin s => x (finProdFinEquiv (i,j))) (fun _ => hx _))
 rw [Fintype.card_fin] at subs
 refine subs.bind ?_
 intro u hu
 choose v hv a wa va using hu
 have pw:=Ticket.Buys.several (fun i => powerGate F.hp (hn.trans (F.n hs))
  (F.fine hs) le_rfl h.1 (F.width_log hs) (wa i))
 rw [Fintype.card_fin] at pw
 refine ((pw.le (F.fee_ok hs)).map ?_)
 intro u' hu'
 choose v' hv' b wb vb using hu'
 refine ⟨_,F.small_combine hs hπ wb,?_⟩
 intro t ht
 have e:t (combine π b)=combine (t π) (fun i => t (b i)):=by
  simp [combine]
 rw [e]
 exact PrefixGate.step F.huge hs F.hp (F.fine hs) (F.margin hs)
  (fun i => va i t (hv i ht.1)) (fun i => vb i t (hv' i ht.2))
lemma can (hn:base W≤F.N) (hπ:Small π F.N) (k:ℕ):
  F.Can π (F.p^k):=by
 induction k with
 | zero => rw [pow_zero]; exact F.single
 | succ k ih =>
   rw [pow_succ']
   exact F.step hn hπ (pow_pos F.hp.prime.pos _) ih
end Frame
end BSD.H.Gates.PrefixGate
namespace BSD.H.Gates
open PrefixGate
def prefixCost:=PrefixGate.cost
lemma prefixGate {W:Type} [CommRing W] [Shop W] [Digits W]
  {p} (hp:PrimeChoice p) {m} (hm : ∃ k:ℕ,m=p^k)
  {N} (hn:base W≤N) (hc:prefixCost≤N)
  {π:W} (hπ:Small π N)
  {B} (hb:1≤B) (hl:p=3 → Real.log B≤N)
  {x:Fin m → W} (hx : ∀ i,Small (x i) B):
  tickets.Buys ((m:ℝ)/N) (fun u =>
   ∃ y,Small y ((B*N^prefixCost)^m) ∧
    ∀ t∈u,Valid p N (t π) (fun i => t (x i)) (t y)):=by
 obtain ⟨k,rfl⟩:=hm
 let F:Frame:=⟨p,hp,N,Shop.base_ge.trans hn,hc,B,hb,hl⟩
 have fee:F.fee (p^k)≤((p^k:ℕ):ℝ)/F.N:=
  div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) F.np.le
 refine (((F.can hn hπ k).2 x hx).le fee).map ?_
 rintro u ⟨y,hy,v⟩
 exact ⟨_,hy.mono (F.width_le (pow_pos hp.prime.pos _)),v⟩
end BSD.H.Gates
end
namespace BSD.H.Gates
namespace Token
variable {W:Type} [CommRing W] [Shop W] (P:Purse W) (D:ℕ) (b:W) (z:ℕ → W)
private structure Good (s:ℕ) (u:Set (Test W)) (c:ℕ → W):Prop where
 zero:c 0=b
 width (k):Small (c k) (P.bound s)
 color : ∀ t∈u,Color t D b z s c
variable {P D b z}
private lemma Good.mono {s u c} (g:Good P D b z s u c) {v} (h:v⊆u):
  Good P D b z s v c:=
 ⟨g.zero,g.width,fun _ e => g.color _ (h e)⟩
variable (P D) (one:Small (1:W) 1) (hb:Small b 1) (hz : ∀ s,Paid s → Small (z s) 1)
include hb hz
private lemma leaf_good {s} (hs:s<1000000) (u):
  Good P D b z s u (leaf b z s):=by
 refine ⟨leaf_zero .., ?_,fun t _ => color_leaf hs t⟩
 intro k
 unfold leaf
 split
 · exact hb.mono (P.bound_ge _)
 split
 · rename_i h
   exact (hz s ⟨h.2,hs⟩).mono (P.bound_ge _)
 · exact Shop.zero.mono (P.bp _).le
include one
private lemma step (s) (u) (c:ℕ → ℕ → W) (h : ∀ i<s,Good P D b z i u (c i)):
  tickets.Buys (P.spent (s+1)-P.spent s) (fun v => ∃ x,Good P D b z s (u∩v) x):=by
 rcases lt_or_ge s 1000000 with hs|hs
 · exact .pure (le_trans (by positivity) (P.spend s)) ⟨_,leaf_good P D hb hz hs _⟩
 let n:Node:=⟨s,hs⟩
 have r:=run_deposits n.knob (P.knob n) (P.card n)
  (P.word_fits n one (fun i e => (h i e).width))
 refine (r.buys.le (P.pay n)).map ?_
 rintro v ⟨H,card,w,V⟩
 refine ⟨n.update H b,n.update_zero H,P.small_update n H hb card w,?_⟩
 intro t ht
 exact Node.color_update (fun i hi => (h i hi).zero)
  (fun i hi => (h i hi).color t ht.1) (V t ht.2)
private lemma table (s):
  tickets.Buys (P.spent s) (fun u => ∀ i<s, ∃ x,Good P D b z i u x):=by
 induction s with
 | zero => exact .pure (by simp) (by simp)
 | succ s ih =>
   refine ih.bind ?_
   intro u h
   choose! c hc using h
   refine (step P D one hb hz s u c hc).map ?_
   intro v hv i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e|rfl
   · exact ⟨_,(hc i e).mono Set.inter_subset_left⟩
   · exact hv
private theorem run {m} (hm : 0 < m) (hd : P.N ^ expense ≤ (D:ℝ)) :
  tickets.Buys (1/P.N) (fun u =>
   ∃ y,Small (y-(D:W)^root m*b) ((D:ℝ)^root m/P.N) ∧
    ∀ t∈u,t b^2=t b → Valid m D (t b) (fun s => t (z s)) (t y)):=by
 refine ((table P D one hb hz (root m+1)).le (P.spent_le _)).map ?_
 intro u h
 obtain ⟨c,g⟩:=h (root m) (Nat.lt_succ_self _)
 refine ⟨trunc D (root m) m c, ?_,fun t ht => (g.color t ht).valid hm g.zero⟩
 rw [← g.zero]
 exact (small_trunc ((one_le_pow₀ P.one).trans hd)
  (root_ge m) (P.bp _).le g.width).mono (P.tail hd hm)
end Token
section
open Token
lemma uniform_token:
  ∃ c:ℕ, ∀ {W:Type} [CommRing W] [Shop W],
   Small (1:W) 1 → ∀ (b:W) (z:ℕ → W),
   Small b 1 → (∀ s,Paid s → Small (z s) 1) →
   ∀ {m}, 0 < m → ∀ {N}, base W ≤ N → c ≤ N →
   ∀ {D:ℕ},N^c≤(D:ℝ) →
   tickets.Buys (1/N) (fun u =>
    ∃ y,Small (y-(D:W)^root m*b) ((D:ℝ)^root m/N) ∧
     ∀ t∈u,t b^2=t b → Valid m D (t b) (fun s => t (z s)) (t y)):=by
 use expense
 intro W _ _ one b z hb hz m hm N hn he D hd
 exact Token.run ⟨N,hn,(Nat.cast_le.mpr C_le).trans he⟩ D one hb hz hm hd
def tokenCost:=uniform_token.choose
lemma tokenGate {W:Type} [CommRing W] [Shop W]
  (one:Small (1:W) 1) {b} {z:ℕ → W} (hb:Small b 1) (hz : ∀ s,Paid s → Small (z s) 1)
  {m} (hm : 0 < m) {N} (hn : base W ≤ N) (he : tokenCost ≤ N)
  {D:ℕ} (hd:N^tokenCost≤(D:ℝ)):
  tickets.Buys (1/N) (fun u =>
   ∃ y,Small (y-(D:W)^root m*b) ((D:ℝ)^root m/N) ∧
    ∀ t∈u,t b^2=t b → Valid m D (t b) (fun s => t (z s)) (t y)):=
 uniform_token.choose_spec one b z hb hz hm hn he hd
end
end Gates
namespace Packet.Spectral
open NumberField Gates
variable {K:Type} [Field K] [NumberField K]
 {p:Nat.Primes} {A:BandAlg (CPlus p)} {e:Axis}
variable (K A e) in
abbrev Ring:Type:=(A.twistPrism K).nonnegative e
variable (K A) in
abbrev Ambient:=Twist (Font p A) K
lemma listen_val (x:(Ring K A e)) (P:Page) (I:Band):
  (listen I x).val=A.twistProj P (I.cell e) x:=by
 rw [Realize.listen_val _ _ P,BandAlg.twistPrism_proj]
lemma scalar {x:(Ring K A e)} {c:𝓞 K} (hx:x.val=Twist.inc _ c):
  PrefixGate.Scalar x:=by
 intro I y
 apply Subtype.ext
 rw [listen_val _ default,MulMemClass.coe_mul,MulMemClass.coe_mul,hx,
  listen_val _ default,BandAlg.twistProj_inc_mul]
private def Slice (f:(Ring K A e) →+ (Ring K A e)):=
 ∃ (P:Page) (U:Cell), ∀ x,(f x).val=A.twistProj P U x.val
private lemma low (a):Slice (lo a:(Ring K A e) →+ (Ring K A e)):=by
 refine ⟨default,?_⟩
 by_cases ha:0<a
 · exact ⟨_,fun x => (Realize.lo_pos x default ha).trans (BandAlg.twistPrism_proj ..)⟩
 · exact ⟨⊥,fun x => by rw [Realize.lo_nonpos _ ha,BandAlg.twistProj_bot]; rfl⟩
private lemma high (l a b):Slice (up l a b:(Ring K A e) →+ (Ring K A e)):=
 ⟨_,_,fun x => (Realize.up_val x a b (Realize.fits_sheet l l rfl)).trans
  (BandAlg.twistPrism_proj ..)⟩
def ink (D:(Ambient K A) → Prop) (zero:D 0)
  (add : ∀ {x y},D x → D y → D (x+y))
  (neg : ∀ {x},D x → D (-x))
  (proj : ∀ {x},D x → ∀ P U,D (A.twistProj P U x)):
  Gates.Ink (Ring K A e) where
 holds x:=D x.val
 zero:=zero
 add:=add
 neg:=neg
 lo h a:=by obtain ⟨P,U,g⟩:=low (K:=K) (A:=A) (e:=e) a; rw [g]; exact proj h _ _
 up h l a b:=by
  obtain ⟨P,U,g⟩:=high (K:=K) (A:=A) (e:=e) l a b
  rw [g]
  exact proj h _ _
variable (A e) in
def tag (σ:K →+* CPlus p):FilterInk (Ring K A e) where
 ink n:=ink (Twist.Tag 0 σ n) .zero Twist.Tag.add Twist.Tag.neg Twist.Tag.proj
 mix _ _ _ _ hx hy:=Twist.Tag.mul hx hy
 all _:=Twist.Tag.zero_order
 lower h _ hx:=Twist.Tag.mono hx h
variable (K A e) in
def quiet:FilterInk (Ring K A e) where
 ink n:=ink (fun x => n≠0 → x∈Twist.hush p K A)
  (fun _ => zero_mem _)
  (fun hx hy ne => add_mem (hx ne) (hy ne))
  (fun hx ne => neg_mem (hx ne))
  (fun hx P U ne => Twist.proj_hush P U (hx ne))
 mix m n _ _ hx hy ne:=by
  by_cases h:m=0
  · exact Ideal.mul_mem_left _ _ (hy (by omega))
  · exact Ideal.mul_mem_right _ _ (hx h)
 all _ ne:=(ne rfl).elim
 lower h _ hx ne:=hx (by omega)
lemma tag_iff (σ:K →+* CPlus p) (n) (x:(Ring K A e)):
  tag A e σ n x ↔ Twist.Tag 0 σ n x.val:=Iff.rfl
lemma quiet_iff (x:(Ring K A e)):
  quiet K A e 1 x ↔ x.val∈Twist.hush p K A:=by
 change (1≠(0:ℕ) → _) ↔ _
 simp
open PrefixGate
def Level (d:ℕ) (x:(Ring K A e)):Prop:=
 ∀ I,(listen I x).val∈Twist.blot ((p.val:(Ambient K A))^d)
variable {S:Type} [CommRing S] {f:Ambient K A →+* S}
private lemma proj_quot (hf:Twist.Hushed f) (c:𝓞 K) (P:Page) (U:Cell):
  ∃ g:S →+ S,Respects (f (Twist.inc _ c)) g ∧
   ∀ x,f (A.twistProj P U x)=g (f x):=by
 let F:=f.toAddMonoidHom
 let G:=F.comp (A.twistProj P U).toAddMonoidHom
 have h:F.ker≤G.ker:=
  fun x hx => (hf.ker _).mpr (Twist.proj_hush _ _ ((hf.ker x).mp hx))
 obtain ⟨g,hg⟩:=(F.liftOfSurjective hf.surj).symm.surjective ⟨G,h⟩
 have eq:G=g.comp F:=congrArg Subtype.val hg.symm
 have ok (x):f (A.twistProj P U x)=g (f x):=DFunLike.congr_fun eq x
 refine ⟨g,?_,ok⟩
 rintro x
 obtain ⟨x,rfl⟩:=hf.surj x
 rw [← map_mul,← ok,← ok,BandAlg.twistProj_inc_mul,map_mul]
variable [Places K] {c:𝓞 K}
private lemma reflect (hf:Twist.Hushed f) (hc:Twist.Pin p c) (P:Page) (U:Cell)
  {x:(Ambient K A)}
  (hx:f (Twist.inc _ c)∣f (A.twistProj P (U.dilate p.val) (x^p.val))):
  f (Twist.inc _ c)∣f (A.twistProj P U x):=by
 have h:=map_dvd f ((hc.tw_dvd_p A).trans (Twist.proj_pow A P U x))
 rw [map_sub,map_pow f] at h
 exact (hf.reduced hc _).mp ((dvd_sub_right hx).mp h)
omit [Places K] in
private lemma level_iff (hf:Twist.Hushed f) (d:ℕ) (x:(Ring K A e)):
  Level d x ↔ PrefixGate.Level p.val (f.comp (Subring.subtype _)) d x:=by
 unfold Level PrefixGate.Level
 simp only [← hf.dvd,map_pow,map_natCast]
 rfl
private lemma workshop (hf:Twist.Hushed f) (hc:Twist.Pin p c)
  (hp:PrimeChoice p.val) {π:(Ring K A e)} (hπ:π.val=Twist.inc _ c):
  Nonempty (Workshop p.val π (f.comp (Subring.subtype _))):=by
 let ρ:(Ring K A e) →+* S:=f.comp (Subring.subtype _)
 have c_eq:ρ π=f (Twist.inc _ c):=congrArg f hπ
 choose g respects spec using proj_quot hf c
 have dc (t:(Ring K A e) →+ (Ring K A e)) (h:Slice t):Descends ρ π t:=by
  obtain ⟨P,U,e⟩:=h
  refine ⟨g P U,c_eq.symm ▸ respects P U,fun x => ?_⟩
  exact (congrArg f (e x)).trans (spec P U x)
 change Nonempty (Workshop _ _ ρ)
 exact ⟨{
  hp:=hp
  pi_div:=by rw [c_eq]; simpa using map_dvd f (hc.tw_dvd_p A)
  p_div:=by
   obtain ⟨N,hN⟩:=hc.p_dvd_pow
   refine ⟨N,?_⟩
   rw [c_eq]
   simpa using map_dvd f (map_dvd (Twist.inc _) hN)
  p_reg:=hf.regular_p.left
  low t:=dc _ (low t)
  high l a b:=dc _ (high l a b)
  hear I:=g default (I.cell e)
  respects I:=by rw [c_eq]; exact respects _ _
  compat I x:=(congrArg f (listen_val _ default _)).trans (spec _ _ x)
  reflect I J a b x:=by
   obtain ⟨x,rfl⟩:=hf.surj x
   rw [c_eq,← map_pow,← spec,← spec]
   have eq:(J.cell e).dilate p.val=I.cell e:=by
    unfold Band.cell
    rw [Cell.dilate_band (Nat.cast_pos.mpr hp.prime.pos),a,b]
   rw [← eq]
   exact reflect hf hc _ _
 }⟩
lemma recover (hc:Twist.Pin p c) (hp:PrimeChoice p.val)
  {π:(Ring K A e)} (hπ:π.val=Twist.inc _ c):
  Recover p.val π Level:=by
 obtain ⟨S,_,f,hf⟩:=Twist.exists_hushed p K A
 obtain ⟨w⟩:=workshop hf hc hp hπ
 intro h hfine x y pow d g i
 exact (level_iff hf ..).mpr (w.recover h hfine x y pow d ((level_iff hf ..).mp g) i)
end CurveBSD.BSD.H.Packet.Spectral
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter
variable {ι I K D L:Type}
lemma Reel.record_tuple [CommMonoidWithZero K] {E:I → Type} [Fintype I]
  (c:ι → Point) (f:D → (i:I) → E i):
  Reel.record (K:=K) c f = ∏ i,Reel.record c (fun x => f x i):=by
 funext k
 simp only [Finset.prod_apply,Reel.record_apply]
 let A:Factor Point K D:=Factor.record (c k) f
 let B (i:I):Factor Point K D:=Factor.record (c k) (fun x => f x i)
 have ab (i:I):A*B i=A:=by
  have h:A.Holds (c k) f:=Factor.holds_record ..
  exact Factor.Holds.mul_record (fun _ _ e => congrFun (h e) i)
 have prod (s:Finset I):A * ∏ i∈s,B i=A:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h, ← mul_assoc,ab,ih]
 have holds (i:I):(∏ i,B i).Holds (c k) (fun x => f x i):=
  (Factor.holds_record ..).dvd (Finset.dvd_prod_of_mem B (Finset.mem_univ i))
 have ba:(∏ i,B i).Holds (c k) f:=
  fun _ _ e => funext fun i => holds i e
 exact (prod Finset.univ).symm.trans ((mul_comm ..).trans ba.mul_record)
variable {p:Nat.Primes} {P:Page} {s:Shell p}
lemma detector_cast (p:Nat.Primes) (k:ℕ) (P:Page) (s:Shell p) (d:Base):
  Detector ((Tests.single (DRow.cast p k) (pitch d)).gaze P s)
   (Reel.record (locs fun _ => d) id) where
 persistent:=Tests.persistent ..
 enforce {_ _} _ _ {Z F c r} live h dvd:=by
  rw [Zoom.play_record] at dvd
  have h':Z.Holds F (locs (jog c d)) r:=(Zoom.holds_record ..).of_dvd dvd
  have m:=live.moves (d := -d) h' h (.of_forall fun i => by simp [jog])
  rw [Tests.gaze_single]
  apply Eventually.of_forall
  intro q
  rw [show pitch d q=0-pitch (-d) q by simp]
  exact m.gDepth .zero_bound
 safe good h:=by
  rw [Zoom.play_record]
  have g:=good.record_safe (v:=0) (by rw [jog_zero]; exact h) d
  exact ⟨g.1,sub_nonneg.mp g.2⟩
 free {_ _} _ _ {l F c r} good h g:=by
  let x:=fun i => ((r i).val:ℤ)
  have eq:(fun i => (x i:ZMod (p.val^k)))=r:=by funext i; simp [x]
  rw [Zoom.play_record]
  rw [Tests.gaze_single] at g
  have h':=h
  rw [← eq] at h'
  have dep : ∀ᵐ q ∂s.μ,
    (l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x):=by
   simpa [Zoom.mic_font,Listener.readZ_eq,x] using g
  have t:=(Copy.free s good h' dep).hi
  rw [eq,show (fun i => c i+d)=(fun _ => d)+c from funext fun i => add_comm ..] at t
  exact sub_nonpos.mp t
namespace Detector
variable [AddCommGroup D]
lemma comp {E:Type} [AddCommGroup E]
  {e:Etch p E} {X:Reel Temp (CPlus p) E}
  (det:Detector (e.gaze P s) X)
  (f:D →+ E):
  Detector ((e.comp f).gaze P s) (Reel.pull f X):=by
 rw [Tests.gaze_comp]; exact det.pull f
lemma concat {e e':Etch p D} {X Y:Reel Temp (CPlus p) D}
  (det:Detector (e.gaze P s) X) (det':Detector (e'.gaze P s) Y):
  Detector ((e.concat e').gaze P s) (X*Y):=by
 rw [Tests.gaze_concat]; exact det.mul det'
lemma rows (e:Etch p D) [Fintype e.ι] {X:e.ι → Reel Temp (CPlus p) D}
  (det : ∀ i,Detector ((Tests.single (e.row i) (e.threshold i)).gaze P s) (X i)):
  Detector (e.gaze P s) (∏ i,X i):=by
 refine (Detector.prod_univ det).congr ?_
 simp [Tests.gaze_iff]
lemma cast_record (k:ℕ) (P:Page) (s:Shell p) (d:Base)
  (f:D →+ ZMod (p.val^k)):
  Detector ((Tests.single ((DRow.cast p k).comp f) (pitch d)).gaze P s)
   (Reel.record (locs fun _ => d) f):=by
 have h:=(detector_cast p k P s d).comp f
 rw [Reel.pull_record] at h
 exact h
lemma basis (f:Bits.Format p D) (P:Page) (s:Shell p) (d:Base):
  Detector ((Tests.basis f (pitch d)).gaze P s) (Reel.record (locs fun _ => d) id):=by
 let:Fintype f.ι:=Fintype.ofFinite _
 rw [Reel.record_congr _ (fun _ _ => f.e.injective.eq_iff.symm),Reel.record_tuple]
 let:Fintype (Tests.basis f (pitch d)).ι:=inferInstanceAs (Fintype f.ι)
 exact Detector.rows _ (fun i => cast_record _ P s d (f.coord i))
variable [Finite D]
lemma full (hD:Dies p D) (P:Page) (s:Shell p) (d:Base):
  Detector ((Tests.full p D (pitch d)).gaze P s) (Reel.record (locs fun _ => d) id):=by
 rw [Tests.full_of_dies hD]
 exact .basis ..
lemma shift_record {e:Etch p D} {X:Reel Temp (CPlus p) D}
  (det:Detector (e.gaze P s) X) (hD:Dies p D) (d:Base):
  Detector ((e.shift (pitch d)).gaze P s)
   (Reel.record (locs fun _ => d) id*Reel.shift (fun _ => d) X) where
 persistent:=Tests.persistent ..
 enforce {_ _} _ _ {Z F c t} live h dvd:=by
  rw [map_mul,Zoom.play_shift] at dvd
  have rd:=dvd.mono fun _ e => dvd_of_mul_right_dvd e
  have g:=(full hD P s d).enforce live h rd
  rw [Zoom.play_record] at rd
  have h':Z.Holds F (locs (jog c d)) t:=
   (Zoom.holds_record ..).of_dvd rd
  have f:=det.enforce live h' (dvd.mono fun _ e => dvd_of_mul_left_dvd e)
  rw [Tests.shift,Tests.gaze_concat]
  exact ⟨Tests.move_back _ (live.moves h' h
   (.of_forall fun i => by simp [jog])) f,g⟩
 safe good h:=by
  rw [map_mul,Zoom.play_shift,← mul_assoc,Zoom.play_record]
  have r:=(full hD P s d).safe good h
  rw [Zoom.play_record] at r
  have v:=det.safe r.1 ((Zoom.holds_record ..).mul_left _)
  exact ⟨v.1,r.2.trans v.2⟩
 free {_ _} _ _ {l F c t} good h g:=by
  rw [Tests.shift,Tests.gaze_concat] at g
  have r:=full hD P s d
  have r1:=r.good good h
  rw [map_mul,Zoom.play_shift,← mul_assoc]
  refine le_trans ?_ (r.free good h g.2)
  rw [Zoom.play_record] at r1 ⊢
  have h':l.Holds (F*Reel.record (locs (jog c d)) t) (locs (jog c d)) t:=
   (Zoom.holds_record ..).mul_left _
  have b:=((e.boost (pitch d)).persistent P s).extend good.live r1.live h
   (.of_forall fun _ => dvd_mul_right ..) g.1
  have m:=r1.live.moves (d:=d) (h.mul _) h' (.of_forall fun _ => add_comm ..)
  exact det.free r1 h' (Tests.move e m b)
lemma shift {e:Etch p D} {X:Reel Temp (CPlus p) D}
  (det:Detector (e.gaze P s) X) (hD:Dies p D) (d:Base):
  Detector ((e.shift (pitch d)).gaze P s)
   (Reel.shift (fun _ => d) (Reel.record 0 id*X)):=by
 rw [map_mul,Reel.shift_record_zero]; exact det.shift_record hD d
end Detector
namespace Detector
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
 [Finite D] [Nonempty D]
variable (l:Lens ι K) (c:ι → Base)
  {X Y:Reel Temp K D} {g h:Gaze K D}
omit [Finite D] [Nonempty D] [IsUltrametricDist K] [CompleteSpace K] in
lemma holds_alone (X:Reel Temp K D):
  l.Holds (l.play c id (Reel.record 0 id*X)) (locs c) id:=by
 rw [map_mul,Zoom.play_record_zero]
 exact (l.holds_record ..).mul _
lemma good_alone (det:Detector g X):
  l.Good (l.play c id (Reel.record 0 id*X)):=by
 rw [map_mul,Zoom.play_record_zero]
 exact det.good (l.record_id _).1 (l.holds_record ..)
lemma enforces_alone (det:Detector g X):
  g _ (l.mic (l.play c id (Reel.record 0 id*X)) c id):=
 det.enforce (det.good_alone l c).live (holds_alone ..)
  (.of_forall fun i => by rw [map_mul,Pi.mul_apply]; exact dvd_mul_left ..)
end Detector
variable [AddCommGroup D] {e e':Etch p D}
variable {X Y:Reel Temp (CPlus p) D}
namespace Tests.Nice
lemma tame (h:e.Nice s):e.Tame s.μ:=tame_of_integrable h.int
lemma weight (h:e.Nice s):
  Integrable e.weight s.μ:=
 h.tame.integrable
lemma len (h:e.Nice s) (h':e'.Nice s):
  Integrable (fun q => Ink.len (e.kernel q) (e'.kernel q)) s.μ:=h.tame.integrable_len h'.tame
end Tests.Nice
namespace Detector
section
variable {l:Lens ι (CPlus p)} [Finite L] [Nonempty L]
 {F:Reel ι (CPlus p) L} {z:L → D} {c:ι → Base}
lemma fee_given (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (old:e'.Nice s) (good:l.Good F)
  (held:l.Holds F (locs c) z)
  (ok:e'.gaze P s _ (l.mic F c z)):
  l.inc F (l.play c z X) ≤ ∫ q,Ink.len (e'.kernel q) (e.kernel q) ∂s.μ:=by
 refine fee (f:=id) det nice.lower good held (old.len nice) ?_
 filter_upwards [ok] with q pass
 exact ⟨_,pass,le_rfl⟩
lemma fee_weight (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (good:l.Good F)
  (held:l.Holds F (locs c) z):
  l.inc F (l.play c z X) ≤ ∫ q,e.weight q ∂s.μ:=by
 simpa [Tests.weight] using det.fee_given nice .empty good held (by simp)
end
variable [Finite D] (l:Lens ι (CPlus p)) (c:ι → Base)
lemma press_upper (det:Detector (e.gaze P s) X)
  (nice:e.Nice s):
  l.press (l.play c id (Reel.record 0 id*X)) ≤ ∫ q,e.weight q ∂s.μ:=by
 rw [map_mul,Zoom.play_record_zero]
 have h:=det.fee_weight nice (l.record_id _).1 (l.holds_record (locs c) id)
 rwa [Lens.inc,(l.record_id _).2,sub_zero] at h
private lemma lower_from (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (det':Detector (e'.gaze P s) Y) (nice':e'.Nice s)
  (lb:(∫ q,e'.weight q ∂s.μ)≤l.press (l.play c id (Reel.record 0 id*Y))):
  (∫ q,e.weight q ∂s.μ)≤l.press (l.play c id (Reel.record 0 id*X))
   + ∫ q,Ink.len (e'.kernel q) (e.kernel q) ∂s.μ:=by
 have ext:=det'.fee_given nice' nice (det.good_alone l c)
  (holds_alone ..) (det.enforces_alone ..)
 have mono:=(det.safe (det'.good_alone l c) (holds_alone ..)).2
 have eq:(∫ q,e.weight q ∂s.μ) + ∫ q,Ink.len (e.kernel q) (e'.kernel q) ∂s.μ =
   (∫ q,e'.weight q ∂s.μ) + ∫ q,Ink.len (e'.kernel q) (e.kernel q) ∂s.μ:=by
  rw [← integral_add nice.weight (nice.len nice'),
   ← integral_add nice'.weight (nice'.len nice)]
  exact integral_congr_ae (.of_forall fun q => Ink.len_swap
   (e.thin _) (e'.thin _))
 rw [Lens.inc, ← map_mul,mul_right_comm,map_mul] at ext
 linarith
private def opp (p:Nat.Primes) (D:Type) [AddCommGroup D] [Finite D]
  (d:Base):Etch p D:=
 (Tests.full p D (pitch d)).concat (Tests.full p D (pitch (-d)))
private lemma opp_nice (d:Base):(opp p D d).Nice s:=
 .concat (.full_pitch d) (.full_pitch (-d))
private lemma opp_kernel (hD:Dies p D) (d:Base) (q:Plane):
  (opp p D d).kernel q=Ink.slide (max (pitch d q) (pitch (-d) q)) ⊤:=by
 simp only [opp,Tests.kernel_concat,Tests.kernel_full hD]
 rcases le_total (pitch d q) (pitch (-d) q) with le|le
 · rw [max_eq_right le,inf_eq_right.mpr (Ink.slide_anti le _)]
 · rw [max_eq_left le,inf_eq_left.mpr (Ink.slide_anti le _)]
private lemma opp_price (hD:Dies p D) (d:Base):
  (∫ q,(opp p D d).weight q ∂s.μ)=dist d (-d)*Real.log (Nat.card D):=by
 have eq q:(opp p D d).weight q=Real.log (Nat.card D)/Real.log p *
   max (pitch d q) (pitch (-d) q):=by
  have nn : 0 ≤ max (pitch d q) (pitch (-d) q) := by
   rw [pitch_neg, ← abs_eq_max_neg]
   exact abs_nonneg _
  rw [Tests.weight,opp_kernel hD,Bits.len_slide_top hD,
   posPart_of_nonneg nn]
 simp_rw [eq]
 rw [integral_const_mul,s.integral_max_pitch, ← mul_assoc,
  div_mul_cancel₀ _ (Ink.logp_pos p).ne',mul_comm]
private lemma lower (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (hD:Dies p D) (d:Base):
  (∫ q,e.weight q ∂s.μ)≤l.press (l.play c id (Reel.record 0 id*X))
   + ∫ q,Ink.len ((opp p D d).kernel q) (e.kernel q) ∂s.μ:=by
 have det':=(full hD P s d).concat (full hD P s (-d))
 refine det.lower_from l c nice det' (opp_nice d) ?_
 have pair:=l.record_pair (L:=D) (x:=locs (jog c d)) (y:=locs (jog c (-d)))
  (d:=dist d (-d)) (by simp only [dist_jog]; exact tendsto_const_nhds)
 have g:=det'.good_alone l c
 rw [map_mul,map_mul,Zoom.play_record_zero,mul_comm (Reel.record (locs c) _),
  Zoom.play_record,Zoom.play_record] at g ⊢
 exact (opp_price hD d).le.trans (pair.2.ge.trans (sub_nonneg.mp (pair.1.record_nonneg g)))
lemma press_alone (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (hD:Dies p D):
  l.press (l.play c id (Reel.record 0 id*X)) = ∫ q,e.weight q ∂s.μ:=by
 refine (det.press_upper l c nice).antisymm ?_
 obtain ⟨d,hd⟩:=s.exists_opposites
 have t:Tendsto (fun n => ∫ q,
   Ink.len ((opp p D (d n)).kernel q) (e.kernel q) ∂s.μ) atTop (nhds 0):=by
  rw [← integral_zero (G:=ℝ) (μ:=s.μ)]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
   ((opp_nice _).len nice).aestronglyMeasurable) nice.weight ?_ ?_
  · intro n
    filter_upwards with q
    rw [Real.norm_of_nonneg (Ink.len_nonneg ..)]
    exact Ink.len_le_top _ (e.thin _)
  filter_upwards [s.ae_region] with q qm
  obtain ⟨b,hb⟩:=(Set.finite_range (fun i => e.threshold i q)).bddAbove
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hd q qm).eventually_ge_atTop b] with n hn
  rw [opp_kernel hD,Ink.len_zero (e.slide_le_kernel fun i =>
   (hb (Set.mem_range_self i)).trans hn)]
 rw [← add_zero (l.press _)]
 exact ge_of_tendsto (t.const_add _) (.of_forall fun n => det.lower l c nice hD _)
lemma pair (det:Detector (e.gaze P s) X)
  (nice:e.Nice s) (det':Detector (e'.gaze P s) Y) (nice':e'.Nice s)
  (hD:Dies p D) (d:Base):
  let Z:=l.play c id (Reel.record 0 id*X *
   Reel.shift (fun _ => d) (Reel.record 0 id*Y))
  l.Good Z∧l.press Z = ∫ q,(e.concat (e'.shift (pitch d))).weight q ∂s.μ:=by
 rw [mul_assoc]
 have h:=det.concat (det'.shift hD d)
 exact ⟨h.good_alone .., h.press_alone l c (nice.concat (nice'.shift_pitch _)) hD⟩
end Detector
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set
abbrev size (q:Nat.Primes):ℝ:=q.1
def weight (q:Nat.Primes):=log (size q)/size q
lemma one_lt_size (q):1<size q:=by unfold size; exact_mod_cast q.2.one_lt
lemma size_pos (q):0<size q:=zero_lt_one.trans (one_lt_size q)
lemma weight_pos (q):0<weight q:=div_pos (log_pos (one_lt_size q)) (size_pos q)
def primes (x:ℝ):Finset Nat.Primes:=
 (Finset.Ioc 0 ⌊x⌋₊).preimage Subtype.val Subtype.val_injective.injOn
lemma mem_primes {q:Nat.Primes} {x:ℝ}:q∈primes x ↔ size q≤x:=by
 erw [primes,Finset.mem_preimage,Finset.mem_Ioc,and_iff_right q.2.pos]
 exact Nat.le_floor_iff' q.2.pos.ne'
lemma card_primes {x:ℝ} (hx:0≤x):((primes x).card:ℝ)≤x:=by
 rw [← Nat.le_floor_iff hx]
 have:(primes x).card≤(Finset.Ioc 0 ⌊x⌋₊).card:=
  Finset.card_le_card_of_injOn Subtype.val (fun _ h => Finset.mem_preimage.mp h)
   Subtype.val_injective.injOn
 simpa using this
structure Slot where
 a:ℝ
 b:ℝ
 lt:a<b
namespace Slot
variable (y z:Slot)
def dur:ℝ:=y.b-y.a
def mid:ℝ:=(y.a+y.b)/2
def core:Set ℝ:=Ioo y.a y.b
def box:Set ℝ:=Icc y.a y.b
lemma dur_eq:y.dur=y.b-y.a:=rfl
lemma mid_mem:y.mid∈y.core:=by
 change (y.a+y.b)/2∈Ioo y.a y.b
 constructor <;> linarith only [y.lt]
lemma sub:y.core⊆y.box:=Ioo_subset_Icc_self
lemma mid_box:y.mid∈y.box:=y.sub y.mid_mem
lemma abs_sub_le {s t} (hs:s∈y.box) (ht:t∈y.box) : |s-t| ≤ y.dur:=by
 rw [abs_le,y.dur_eq]
 exact ⟨by linarith only [hs.1,ht.2],sub_le_sub hs.2 ht.1⟩
def Hit (d:ℝ):Prop := ∀ t∈y.box,t+d∈z.core
def Touch (d:ℝ):Prop := ∃ t∈y.box,t+d∈z.box
lemma Hit.touch {y z:Slot} {d} (h:y.Hit z d):y.Touch z d:=
 ⟨_,y.mid_box,z.sub (h _ y.mid_box)⟩
lemma touch_diff {d d'} (h:y.Touch z d) (h':y.Touch z d'):
  |d-d'| ≤ y.dur+z.dur:=by
 obtain ⟨t,ht,hz⟩:=h
 obtain ⟨t',ht',hz'⟩:=h'
 rw [show d-d'=(t'-t)+((t+d)-(t'+d')) by ring]
 exact (abs_add_le ..).trans (add_le_add (y.abs_sub_le ht' ht) (z.abs_sub_le hz hz'))
end Slot
structure Cell (F:Level) extends Slot where
 g:F.G
variable {F:Level}
instance:CoeOut (Cell F) Slot:=⟨Cell.toSlot⟩
namespace Cell
variable (y z:Cell F)
def tc:TimeCell:=⟨F,y.g,y.a,y.b,y.lt⟩
def vol:ℝ:=y.tc.mass
lemma vol_pos:0<y.vol:=y.tc.mass_pos
lemma vol_le:y.vol≤y.dur:=
 div_le_self y.tc.dur_pos.le (by exact_mod_cast F.degree_pos)
def Apart:Prop:=y.g=z.g → Disjoint y.core z.core
end Cell
structure Sides (F:Level) (I Y:Type) [Fintype Y] where
 cell:I×Y → Cell F
 apart : ∀ i y y',y≠y' → (cell (i,y)).Apart (cell (i,y'))
 ρ:I×Y → ℝ
 pos : ∀ y,0<ρ y
 total : ∀ i, ∑ y,ρ (i,y)*(cell (i,y)).vol=1
variable {I J Y Z:Type} [Fintype Y] [Fintype Z]
namespace Sides
variable (S:Sides F I Y)
def mass (y:I×Y):=S.ρ y*(S.cell y).vol
lemma mass_pos (y):0<S.mass y:=
 mul_pos (S.pos _) (S.cell y).vol_pos
lemma mass_sum (i) : ∑ y,S.mass (i,y)=1:=S.total i
def Fine (X C:ℝ):Prop:=
 ∀ y,(S.cell y).dur∈Icc (1/X^C) (1/X^6)
def Tiled (i:I):Prop:=
 ∀ y y',(S.cell (i,y):Slot)=(S.cell (i,y'):Slot) ∨
  Disjoint (S.cell (i,y)).core (S.cell (i,y')).core
def Separate:Prop := ∀ y y',y≠y' → (S.cell y).Apart (S.cell y')
def Colored {C} (col:Colors F I C):Prop:=
 ∀ y, ∃ a,col.color y.1 a=(S.cell y).g
def Covers (i:I) (X T:ℝ):Prop:=
 ∀ g:F.G, ∀ t, |t-log X| ≤ T →
  ∃ y:Y,(S.cell (i,y)).g=g∧t∈(S.cell (i,y)).box
end Sides
structure Band (R L X C:ℝ):Prop where
 cr:8≤C
 rr:4≤R
 lower:C^3<L
 upper:L≤X
variable {S:Sides F I Y} {T:Sides F J Z} {R L X C:ℝ}
namespace Band
variable (h:Band R L X C)
include h
lemma c1:1≤C:=(by norm_num:(1:ℝ)≤8).trans h.cr
lemma r1:1≤R:=(by norm_num:(1:ℝ)≤4).trans h.rr
lemma c0:0<C:=zero_lt_one.trans_le h.c1
lemma r0:0<R:=zero_lt_one.trans_le h.r1
lemma below:2*C<L:=by
 refine lt_of_le_of_lt ?_ h.lower
 rw [pow_succ]
 have:C≤C^2:=le_self_pow₀ h.c1 (by decide)
 exact mul_le_mul_of_nonneg_right (by linarith only [this,h.cr]) h.c0.le
lemma l1:1≤L:=by linarith only [h.cr,h.below]
lemma l0:0<L:=zero_lt_one.trans_le h.l1
lemma x0:0<X:=h.l0.trans_le h.upper
lemma x1:1≤X:=h.l1.trans h.upper
lemma lower_div:2<L/C:=(lt_div_iff₀ h.c0).mpr h.below
lemma sqrt_lt : √(C*L)<L/C:=by
 rw [sqrt_lt' (div_pos h.l0 h.c0),div_pow,lt_div_iff₀ (pow_pos h.c0 _),
  show C*L*C^2=C^3*L by ring,sq]
 exact mul_lt_mul_of_pos_right h.lower h.l0
lemma fine_small:C*L*(1/X^6+1/X^6)<1:=by
 rw [← add_div, ← mul_div_assoc,div_lt_one (pow_pos h.x0 _)]
 calc
  _=2*C*L:=by ring
  _<X*X:=mul_lt_mul (h.below.trans_le h.upper) h.upper h.l0 h.x0.le
  _≤X^6:=by rw [← sq]; exact pow_le_pow_right₀ h.x1 (by decide)
end Band
structure Geom (S:Sides F I Y) (T:Sides F J Z) (R L X C:ℝ):Prop where
 band:Band R L X C
 src : ∀ y, ∀ t∈(S.cell y).box,exp (-t)∈Icc (1-1/R) (1+1/R)
 snk : ∀ z, ∀ t∈(T.cell z).box,exp t∈Icc (2*(L/C)) (C*L/2)
 fine_src:S.Fine X C
 fine_snk:T.Fine X C
 sep:T.Separate
 rho_src : ∀ y,S.ρ y≤C*R
 rho_snk : ∀ z,T.ρ z≤C*√R
 rho_sq : ∀ j, ∑ z,T.ρ (j,z)^2*(T.cell (j,z)).vol≤C
 vol : ∀ j, ∑ z,(T.cell (j,z)).vol≤C
 align : ∀ y z (q:Nat.Primes),
  (S.cell y).Touch (T.cell z) (log (size q)) →
   (S.cell y).Hit (T.cell z) (log (size q))
lemma exp_gap {x y B d:ℝ} (hx:exp x≤B) (hy:exp y≤B) (h : |x-y| ≤ d):
  |exp x-exp y| ≤ B*d:=by
 have hd:=(abs_nonneg _).trans h
 have aux (u v:ℝ) (hu:exp u≤B) (hv:u-v≤d):exp u-exp v≤B*d:=by
  have h:=add_one_le_exp (v-u)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  calc
   _≤exp u*(u-v):=by linarith only [h]
   _≤exp u*d:=mul_le_mul_of_nonneg_left hv (exp_pos _).le
   _≤B*d:=mul_le_mul_of_nonneg_right hu hd
 rw [abs_le] at h ⊢
 exact ⟨by linarith only [aux y x hy (by linarith only [h.1])],aux x y hx h.2⟩
namespace Band
variable (h:Band R L X C) {t:ℝ}
include h
lemma src_simple (ht:exp (-t)∈Icc (1-1/R) (1+1/R)):
  1/2≤exp (-t)∧exp (-t)≤2∧exp t≤2 ∧ |t| ≤ 1/2:=by
 have:1/R≤1/4:=one_div_le_one_div_of_le (by norm_num) h.rr
 have hl:3/4≤exp (-t):=by linarith only [ht.1,this]
 have hu:exp t≤4/3:=by
  rw [exp_neg, ← one_div,le_div_iff₀ (exp_pos _)] at hl
  linarith only [hl]
 rw [abs_le]
 refine ⟨?_,?_,?_,?_,?_⟩ <;>
  linarith only [hl,hu,ht.2,this,add_one_le_exp t,add_one_le_exp (-t)]
lemma radius {d} (ht:exp (-t)∈Icc (1-1/R) (1+1/R))
  (hd:exp (t+d)∈Icc (2*(L/C)) (C*L/2)):
  exp d∈Icc (L/C) (C*L):=by
 obtain ⟨hl,hu,_⟩:=h.src_simple ht
 rw [show d = -t+(t+d) by ring,exp_add]
 constructor
 · calc
    _=1/2*(2*(L/C)):=by ring
    _≤_:=mul_le_mul hl hd.1 (mul_nonneg (by norm_num) (div_pos h.l0 h.c0).le) (exp_pos _).le
 · exact (mul_le_mul hu hd.2 (exp_pos _).le (by norm_num)).trans (by apply le_of_eq; ring)
end Band
namespace Geom
variable (g:Geom S T R L X C)
include g
lemma src_exp {y t} (ht:t∈(S.cell y).box):exp t≤2:=
 (g.band.src_simple (g.src y t ht)).2.2.1
lemma src_small {y t} (ht:t∈(S.cell y).box) : |t| ≤ 1/2:=
 (g.band.src_simple (g.src y t ht)).2.2.2
lemma snk_exp {z t} (ht:t∈(T.cell z).box):exp (-t)≤C/L:=by
 rw [exp_neg, ← inv_div]
 exact inv_anti₀ (div_pos g.band.l0 g.band.c0)
  (by linarith only [g.band.lower_div,(g.snk z t ht).1])
lemma lt (y z):(S.cell y).b<(T.cell z).a:=by
 rw [← exp_lt_exp]
 exact (g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)).trans_lt
  (lt_of_lt_of_le (by linarith only [g.band.lower_div])
   (g.snk z _ (left_mem_Icc.mpr (T.cell z).lt.le)).1)
lemma touch_bounds {y z d} (hd:(S.cell y).Touch (T.cell z) d):
  exp d∈Icc (L/C) (C*L):=by
 obtain ⟨_,ht,hd⟩:=hd
 exact g.band.radius (g.src y _ ht) (g.snk z _ hd)
lemma touch_close {y z d d'}
  (hd:(S.cell y).Touch (T.cell z) d)
  (hd':(S.cell y).Touch (T.cell z) d'):
  |exp d-exp d'| ≤ C*L*(1/X^6+1/X^6):=
 exp_gap (g.touch_bounds hd).2 (g.touch_bounds hd').2
  (((S.cell y).touch_diff _ hd hd').trans
   (add_le_add (g.fine_src y).2 (g.fine_snk z).2))
lemma touch_unique {y z d d'} {n m:ℕ}
  (hd:(S.cell y).Touch (T.cell z) d)
  (hd':(S.cell y).Touch (T.cell z) d')
  (hn:exp d=n) (hm:exp d'=m):
  n=m:=by
 have hc:=(g.touch_close hd hd').trans_lt g.band.fine_small
 rw [hn,hm,abs_lt] at hc
 have : -1<(n:ℤ)-m∧(n:ℤ)-m<1:=by exact_mod_cast hc
 omega
lemma hit_bounds {y z q} (hd:(S.cell y).Hit (T.cell z) (log (size q))):
  size q∈Icc (L/C) (C*L):=by
 simpa only [exp_log (size_pos q)] using g.touch_bounds hd.touch
lemma hit_unique {y z q q'}
  (hq:(S.cell y).Hit (T.cell z) (log (size q)))
  (hq':(S.cell y).Hit (T.cell z) (log (size q'))):
  q=q':=
 Subtype.ext (g.touch_unique hq.touch hq'.touch
  (exp_log (size_pos q)) (exp_log (size_pos q')))
lemma hit_shear {y z q} (hq:(S.cell y).Hit (T.cell z) (log (size q))):
  |exp (T.cell z).mid*exp (-(S.cell y).mid)-size q| ≤
   C*L*(1/X^6+1/X^6):=by
 let d:=(T.cell z).mid-(S.cell y).mid
 have:(S.cell y).Touch (T.cell z) d:=
  ⟨_,(S.cell y).mid_box,by simpa [d] using (T.cell z).mid_box⟩
 simpa only [d,sub_eq_add_neg,exp_add,exp_log (size_pos q)] using
  g.touch_close this hq.touch
lemma hit_single {y z z' d}
  (hd:(S.cell y).Hit (T.cell z) d)
  (hd':(S.cell y).Hit (T.cell z') d)
  (he:(T.cell z).g=(T.cell z').g):z=z':=by
 by_contra hn
 exact Set.disjoint_left.mp (g.sep z z' hn he)
  (hd _ (S.cell y).mid_box) (hd' _ (S.cell y).mid_box)
end Geom
def nearL (p:Plan) (n:ℕ):=p.R n*p.B n^10
variable {p:Plan} {n:ℕ} {c:ℝ}
lemma chi_eq (pal:Palette p n c) {q} (hq:q∉pal.bad) {g}
  (he:IsConj (pal.F.res (ratPlace q).arithFrob) g):
  (pal.chi g:p.W (p.M n))=q.val:=by
 obtain ⟨h,rfl⟩:=isConj_iff.mp he
 rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
 exact pal.cyclo q hq
structure Layout (pal:Palette p n c) (C:ℝ) where
 Y:Type
 Zn:Type
 Zf:Type
 [fy:Fintype Y]
 [fn':Fintype Zn]
 [ff:Fintype Zf]
 s:Sides pal.F (Fin p.N) Y
 nside:Sides pal.F (Fin p.r) Zn
 fside:Sides pal.F (Fin 2) Zf
 gn:Geom s nside (p.R n) (nearL p n) (p.X n) C
 gf:Geom s fside (p.R n) (p.X n) (p.X n) C
 src:s.Colored pal.src
 snk:nside.Colored pal.snk
 tiled:fside.Tiled 0
noncomputable instance projection235L357p1:BsdAux.TypeOf (@Layout.fy) := @Layout.fy
noncomputable instance projection235L357p2:BsdAux.TypeOf (@Layout.fn') := @Layout.fn'
noncomputable instance projection235L357p3:BsdAux.TypeOf (@Layout.ff) := @Layout.ff
variable {pal:Palette p n c} (P:Layout pal C)
def Layout.coord (y:Fin p.N×P.Y):=(exp (-(P.s.cell y).mid)-1)*p.R n
lemma Layout.coord_le (y) : |P.coord y| ≤ 1:=by
 obtain ⟨hl,hr⟩:=P.gn.src y _ (P.s.cell y).mid_box
 rw [coord,abs_mul,abs_of_pos (p.R_pos n), ← le_div_iff₀ (p.R_pos n),abs_le]
 constructor <;> linarith only [hl,hr]
lemma Layout.coord_eq (y):1+P.coord y/p.R n=exp (-(P.s.cell y).mid):=by
 rw [coord,mul_div_cancel_right₀ _ (p.R_pos n).ne',add_sub_cancel]
end CurveBSD.BSD.P7.Graph
section
open Filter
namespace CurveBSD.BSD.P7.Graph
open P2 Real
structure Budget (R L X C W H δ:ℝ):Prop extends Band R L X C where
 w1:1≤W
 log_le:Real.log (C*L)≤W
 h1:1≤H
 h_le:H ≤ √R * √L
 src:W*C^4*R/H≤δ/100
 d_le:δ≤1
variable {R L X C W H δ:ℝ}
namespace Budget
def S (_:Budget R L X C W H δ):=W*C^4*R
def T (_:Budget R L X C W H δ):=W*C^4/L
def K (_:Budget R L X C W H δ) := √R * √L
variable (b:Budget R L X C W H δ)
include b
def gap:=b.K*b.T
lemma w0:0<W:=zero_lt_one.trans_le b.w1
lemma h0:0<H:=zero_lt_one.trans_le b.h1
lemma k1:1≤b.K:=b.h1.trans b.h_le
lemma k0:0<b.K:=zero_lt_one.trans_le b.k1
lemma c_pow:C≤C^4:=le_self_pow₀ b.c1 (by decide)
lemma c_w:C≤W*C^4:=
 b.c_pow.trans (le_mul_of_one_le_left (pow_nonneg b.c0.le _) b.w1)
lemma cr_le:C*R≤b.S:=mul_le_mul_of_nonneg_right b.c_w b.r0.le
lemma cl_le:C/L≤b.T:=div_le_div_of_nonneg_right b.c_w b.l0.le
lemma s2:W*(C*R)*2≤b.S:=by
 have h:C*2≤C^4:=calc
  _≤C*C:=mul_le_mul_of_nonneg_left (by linarith only [b.cr]) b.c0.le
  _≤_:=by rw [← sq]; exact pow_le_pow_right₀ b.c1 (by decide)
 calc
  _=W*(C*2)*R:=by ring
  _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h b.w0.le) b.r0.le
lemma t2:W*(C/L)*C≤b.T:=by
 calc
  _=W*C^2/L:=by ring
  _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
   (pow_le_pow_right₀ b.c1 (by decide:2≤4)) b.w0.le) b.l0.le
lemma s1:1≤b.S:=
 (one_le_mul_of_one_le_of_one_le b.c1 b.r1).trans b.cr_le
lemma s0:0<b.S:=zero_lt_one.trans_le b.s1
lemma t0:0<b.T:=(div_pos b.c0 b.l0).trans_le b.cl_le
lemma gap_pos:0<b.gap:=mul_pos b.k0 b.t0
lemma gap_mul:b.gap*b.K=b.S:=by
 have:=b.l0
 unfold gap K T S
 field_simp
 rw [sq_sqrt b.r0.le,sq_sqrt b.l0.le]
 ring
lemma gap_eq:b.gap=W*C^4 * √R / √L:=by
 have:=b.l0
 have:=b.c0
 have:=b.r0
 have:=b.w0
 unfold gap K T
 field_simp
 rw [sq_sqrt b.l0.le]
lemma gap_le:b.gap≤δ/100:=
 le_trans ((le_div_iff₀ b.h0).mpr
  ((mul_le_mul_of_nonneg_left b.h_le b.gap_pos.le).trans b.gap_mul.le)) b.src
lemma t_gap:b.T≤b.gap:=le_mul_of_one_le_left b.t0.le b.k1
lemma dpos:0<δ:=by linarith only [b.gap_le,b.gap_pos]
lemma s_div:b.S/H≤δ/100:=b.src
lemma s_le:b.S≤δ/100*H:=(div_le_iff₀ b.h0).mp b.s_div
lemma ht_le:H*b.T≤δ/100:=
 (mul_le_mul_of_nonneg_right b.h_le b.t0.le).trans b.gap_le
lemma s_small:b.S≤H/100:=by
 rw [← one_div_mul_eq_div]
 exact b.s_le.trans (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right b.d_le (by norm_num)) b.h0.le)
lemma ht_small:H*b.T≤1/100:=
 b.ht_le.trans (div_le_div_of_nonneg_right b.d_le (by norm_num))
lemma mesh:1/X^6≤b.T:=
 le_trans ((one_div_le_one_div_of_le b.l0
   (b.upper.trans (le_self_pow₀ b.x1 (by decide)))).trans
    (div_le_div_of_nonneg_right b.c1 b.l0.le)) b.cl_le
lemma src_mass:C*R*(1/X^6)≤1/100:=by
 have hx:=b.x0
 exact le_trans (mul_le_mul (b.cr_le.trans (b.s_small.trans
  (by linarith only [b.h0]:H/100≤H))) b.mesh (by positivity) b.h0.le)
  b.ht_small
end Budget
namespace Sides
variable {F:Level} {I Y:Type} [Fintype Y] (S:Sides F I Y)
def tip (q:Nat.Primes) (y:I×Y):=exp (S.cell y).b*S.ρ y*log (size q)
def toll (H:ℝ) (q:Nat.Primes) (y:I×Y):=H*(S.ρ y*weight q)
lemma tip_pos (q y):0<S.tip q y:=
 mul_pos (mul_pos (exp_pos _) (S.pos y)) (log_pos (one_lt_size q))
lemma toll_pos (hh:0<H) (q y):0<S.toll H q y:=
 mul_pos hh (mul_pos (S.pos y) (weight_pos q))
end Sides
namespace Geom
open Set
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable (g:Geom S T R L X C) (b:Budget R L X C W H δ)
include g b
lemma src_mass_ok (y):S.mass y≤1/100:=
 (mul_le_mul (g.rho_src _)
  ((S.cell y).vol_le.trans (g.fine_src y).2)
  (S.cell y).vol_pos.le (mul_pos b.c0 b.r0).le).trans b.src_mass
lemma edge_size {y z q}
  (ht:(S.cell y).Hit (T.cell z) (log (size q))):
  T.ρ z*weight q ≤ √R*b.T:=by
 obtain ⟨hl,hr⟩:=g.hit_bounds ht
 have hi:1/size q≤C/L:=by
  simpa using one_div_le_one_div_of_le (div_pos b.l0 b.c0) hl
 rw [weight, ← mul_one_div]
 calc
  _≤(C*√R)*(W*(C/L)):=
   mul_le_mul (g.rho_snk z)
    (mul_le_mul ((log_le_log (size_pos q) hr).trans b.log_le) hi
     (one_div_pos.mpr (size_pos q)).le b.w0.le)
    (mul_pos (log_pos (one_lt_size q)) (one_div_pos.mpr (size_pos q))).le
    (mul_nonneg b.c0.le (sqrt_nonneg _))
  _ = √R*(W*(C/L)*C):=by ring
  _ ≤ √R*b.T:=mul_le_mul_of_nonneg_left b.t2 (sqrt_nonneg _)
lemma edge_small {y z q}
  (ht:(S.cell y).Hit (T.cell z) (log (size q))):
  T.ρ z*weight q≤δ/100:=by
 refine (g.edge_size b ht).trans (le_trans ?_ b.gap_le)
 exact mul_le_mul_of_nonneg_right
  (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr b.l1)) b.t0.le
lemma tip_le {y z q} (ht:(S.cell y).Hit (T.cell z) (log (size q))):
  S.tip q y≤b.S:=
 calc
  _≤2*(C*R)*W:=mul_le_mul
   (mul_le_mul (g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le))
    (g.rho_src y) (S.pos y).le (by norm_num))
   ((log_le_log (size_pos _) (g.hit_bounds ht).2).trans b.log_le)
   (log_pos (one_lt_size q)).le
   (by have:=b.c0; have:=b.r0; positivity)
  _=W*(C*R)*2:=by ring
  _≤_:=b.s2
lemma duration_le {y z q} (ht:(S.cell y).Hit (T.cell z) (log (size q))):
  T.toll H q z+S.tip q y≤δ/50*H:=
 calc
  _≤H*(δ/100)+δ/100*H:= add_le_add (mul_le_mul_of_nonneg_left (g.edge_small b ht) b.h0.le)

    ((g.tip_le b ht).trans b.s_le)
  _=_:=by ring
end Geom
open Filter Topology
variable (p:Plan)
def nearH (n:ℕ):=p.R n*p.B n^4
def copies (n:ℕ) := ⌊√(p.R n) * √(p.X n)/nearH p n⌋₊
def farH (n:ℕ):=copies p n*nearH p n
lemma bands (hc:8≤C):
  ∀ᶠ n in atTop,
   Band (p.R n) (nearL p n) (p.X n) C ∧
   Band (p.R n) (p.X n) (p.X n) C:=by
 obtain ⟨d,hd,h⟩:=p.R_bound
 have hx : ∀ᶠ n in atTop,d*p.X n^p.a*p.B n^10≤p.X n:=by
  have x:=Speed.Rate.fast p.scale
  have b:=Speed.Rate.slow p.scale
  have c:=Speed.Rate.const p.scale (zero_lt_one.trans_le hd)
  refine Speed.Rate.le p.scale ((c.mul (x.rpow p.a)).mul (b.pow 10)) x (Or.inl ?_)
  push_cast
  linarith only [p.a_lt]
 filter_upwards [p.R_tendsto.eventually (eventually_ge_atTop 4),
   p.R_tendsto.eventually (eventually_gt_atTop (C^3)),hx] with n h4 hr hx
 have hl:C^3<nearL p n:=
  hr.trans_le (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n)))
 have hu:nearL p n≤p.X n:=
  (mul_le_mul_of_nonneg_right (h n) (pow_nonneg (p.B_pos n).le 10)).trans hx
 exact ⟨⟨hc,h4,hl,hu⟩,⟨hc,h4,hl.trans_le hu,le_rfl⟩⟩
lemma nearH_ge (n):1≤nearH p n:=
 one_le_mul_of_one_le_of_one_le (p.R_ge n) (one_le_pow₀ (p.one_le_B n))
lemma nearH_pos (n):0<nearH p n:=zero_lt_one.trans_le (nearH_ge p n)
lemma nearH_mul (n):p.B n*nearH p n = √(p.R n) * √(nearL p n):=by
 rw [nearL,nearH,sqrt_mul (p.R_pos n).le, ← mul_assoc (√(p.R n)),mul_self_sqrt (p.R_pos n).le,
  show p.B n^10=(p.B n^5)^2 from pow_mul _ 5 2,
  sqrt_sq (pow_nonneg (p.B_pos n).le _)]
 ring
lemma nearH_le (n):nearH p n ≤ √(p.R n) * √(nearL p n):=
 (le_mul_of_one_le_left (nearH_pos p n).le (p.one_le_B n)).trans (nearH_mul p n).le
lemma farH_le (n):farH p n ≤ √(p.R n) * √(p.X n):=
 (le_div_iff₀ (nearH_pos p n)).mp (Nat.floor_le (by have:=nearH_pos p n; positivity))
lemma farH_asymptotic:
  Tendsto (fun n => farH p n/(√(p.R n) * √(p.X n))) atTop (𝓝 1):=by
 have h:Tendsto (fun n => √(p.R n) * √(p.X n)/nearH p n) atTop atTop:=by
  refine tendsto_atTop_mono' _ ?_ p.B_tendsto
  filter_upwards [bands p le_rfl] with n h
  rw [le_div_iff₀ (nearH_pos p n),nearH_mul]
  gcongr; exact h.1.upper
 refine (tendsto_nat_floor_div_atTop.comp h).congr (fun n => ?_)
 rw [Function.comp_apply,div_div_eq_mul_div]; rfl
lemma farH_ge:
  ∀ᶠ n in atTop,1≤farH p n ∧ √(p.R n) * √(p.X n)≤2*farH p n:=by
 filter_upwards [bands p le_rfl,
  (farH_asymptotic p).eventually (le_mem_nhds (show (1:ℝ)/2<1 by norm_num))]
   with n h hx
 have hk:2 ≤ √(p.R n) * √(p.X n):=
  calc
   _≤p.B n*nearH p n:=
    (p.B_ge n).trans (le_mul_of_one_le_right (p.B_pos n).le (nearH_ge p n))
   _≤_:=by rw [nearH_mul]; gcongr; exact h.1.upper
 have:=(le_div_iff₀ (by linarith only [hk])).mp hx
 constructor <;> linarith only [this,hk]
end CurveBSD.BSD.P7.Graph
end
namespace CurveBSD.BSD.P7.Graph
open P2 Real
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z} {R L X C:ℝ}
lemma conj_frob (v:FPlace F) (h:F.Unram v.p):
  IsConj (F.res (ratPlace v.p).arithFrob) (v.frobOver ℚ):=by
 let i:F →ₐ[ℚ] AlgebraicClosure ℚ:=F.toIntermediateField.val
 obtain ⟨j,hj⟩:=FPlace.exists_over _ v.below_rat
 have he (g):F.res g=GalAbs.quotient i g:=
  AlgEquiv.ext fun x => i.injective
   ((F.coe_res g x).trans (GalAbs.quotient_apply i g x).symm)
 obtain ⟨σ,hσ⟩:=GalAbs.quotient_conj j i
 refine isConj_iff.mpr ⟨σ,?_⟩
 rw [he, ← hσ,FPlace.quotient_arithFrob_of_unramified,hj]
 rw [hj]
 exact (Level.unram_iff_ramificationIdx v).mp h
def above (F:Level) (v:Place ℚ):Finset (Place F):=
 Finset.univ.map (Function.Embedding.subtype (fun w:Place F => w.below ℚ=v))
lemma mem_above {v:Place ℚ} {w:Place F}:w∈above F v ↔ w.below ℚ=v:=by
 simp [above]
lemma sum_above (F:Level) (v:Place ℚ) : ∑ w∈above F v,F.mass w=1:=by
 simp only [above,Finset.sum_map,Function.Embedding.coe_subtype,Level.mass,
  ← Place.relDegree_rat, ← Finset.sum_div, ← Nat.cast_sum,Place.sum_relDegree]
 exact div_self (by exact_mod_cast F.degree_pos.ne')
namespace Cell
def ratio (y z:Cell F):F.G:=y.g⁻¹*z.g
open scoped Classical in
def links (y z:Cell F) (q:Nat.Primes):Finset (Place F):=
 (above F (.finite (ratPlace q))).filter fun w =>
  y.Hit z (log (size q)) ∧ ∃ v:FPlace F,w = .finite v∧v.frobOver ℚ=y.ratio z
lemma mem_links {y z:Cell F} {q:Nat.Primes} {w:Place F}:
  w∈y.links z q ↔ y.Hit z (log (size q)) ∧
   ∃ v:FPlace F,w = .finite v∧v.p=q∧v.frobOver ℚ=y.ratio z:=by
 classical
 rw [links,Finset.mem_filter,mem_above]
 constructor
 · rintro ⟨hp,h,v,rfl,hv⟩
   rw [Place.below_finite,v.below_rat] at hp
   exact ⟨h,v,rfl,Place.finite.inj hp,hv⟩
 · rintro ⟨h,v,rfl,rfl,hv⟩
   exact ⟨by rw [Place.below_finite,v.below_rat],h,v,rfl,hv⟩
open scoped Classical in
lemma links_subset (y z:Cell F) (q:Nat.Primes):
  y.links z q⊆above F (.finite (ratPlace q)):=
 Finset.filter_subset ..
end Cell
namespace Geom
variable (g:Geom S T R L X C)
include g
variable {y:I×Y} {z:J×Z} {q:Nat.Primes}
lemma disjoint_links {z':J×Z} (hn:z≠z') (q q':Nat.Primes) (y):
  Disjoint ((S.cell y).links (T.cell z) q) ((S.cell y).links (T.cell z') q'):=by
 refine Finset.disjoint_left.mpr fun w h h' => ?_
 obtain ⟨ht,v,rfl,rfl,hv⟩:=Cell.mem_links.mp h
 obtain ⟨ht',v',he,rfl,hv'⟩:=Cell.mem_links.mp h'
 obtain rfl:=Place.finite.inj he
 exact hn (g.hit_single ht ht' (mul_left_cancel (hv.symm.trans hv')))
def k (_:Geom S T R L X C) (q:Nat.Primes) (y:I×Y) (z:J×Z):=
 ∑ w∈(S.cell y).links (T.cell z) q,F.mass w
lemma k_nonneg (q y z):0≤g.k q y z:=
 Finset.sum_nonneg fun _ _ => (F.mass_pos _).le
lemma k_le (q y z):g.k q y z≤1:=
 (Finset.sum_le_sum_of_subset_of_nonneg (Cell.links_subset ..)
  (fun _ _ _ => (F.mass_pos _).le)).trans (sum_above ..).le
lemma k_pos_of_mem {w} (h:w∈(S.cell y).links (T.cell z) q):0<g.k q y z:=
 Finset.sum_pos (fun _ _ => F.mass_pos _) ⟨_,h⟩
lemma hit_of_pos (h:0<g.k q y z):
  (S.cell y).Hit (T.cell z) (log (size q)):=by
 obtain ⟨w,hw,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero h.ne'
 exact (Cell.mem_links.mp hw).1
lemma conj_of_pos (hu:F.Unram q) (h:0<g.k q y z):
  IsConj (F.res (ratPlace q).arithFrob) ((S.cell y).ratio (T.cell z)):=by
 obtain ⟨w,hw,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero h.ne'
 obtain ⟨_,v,_,rfl,hv⟩:=Cell.mem_links.mp hw
 exact hv ▸ conj_frob v hu
lemma k_sum (q y j):
  (∑ z,g.k q y (j,z))≤1 ∧
   ((∀ g:F.G, ∃ z,(T.cell (j,z)).g=g ∧
    (S.cell y).Hit (T.cell (j,z)) (log (size q))) →
    (∑ z,g.k q y (j,z))=1):=by
 classical
 let L (z:Z):=(S.cell y).links (T.cell (j,z)) q
 have he:(∑ z,g.k q y (j,z)) = ∑ w∈Finset.univ.biUnion L,F.mass w:=
  (Finset.sum_biUnion (fun z _ z' _ hn =>
   g.disjoint_links (fun h => hn (congrArg Prod.snd h)) q q y)).symm
 have hs:Finset.univ.biUnion L⊆above F (.finite (ratPlace q)):=
  Finset.biUnion_subset.mpr fun z _ => Cell.links_subset ..
 rw [he, ← sum_above F (.finite (ratPlace q))]
 refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (F.mass_pos _).le),
  fun h => Finset.sum_congr (hs.antisymm ?_) (fun _ _ => rfl)⟩
 intro w hw
 have hp:=mem_above.mp hw
 cases w with
 | infinite w => rw [Place.below_infinite] at hp; cases hp
 | finite w =>
   rw [Place.below_finite,w.below_rat] at hp
   obtain ⟨z,hg,ht⟩:=h ((S.cell y).g*w.frobOver ℚ)
   exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,Cell.mem_links.mpr
    ⟨ht,w,rfl,Place.finite.inj hp,by rw [Cell.ratio,hg,inv_mul_cancel_left]⟩⟩
variable (bad:Finset Nat.Primes)
def step (y:I×Y) (z:J×Z):=
 ∑ q∈primes (C*L) \ bad,weight q*g.k q y z
def flow (y:I×Y) (z:J×Z):=
 T.ρ z*g.step bad y z
lemma step_nonneg (y z):0≤g.step bad y z:=
 Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _).le (g.k_nonneg ..)
lemma flow_nonneg (y z):0≤g.flow bad y z:=
 mul_nonneg (T.pos _).le (g.step_nonneg ..)
def Edge (y:I×Y) (z:J×Z) (q:Nat.Primes):Prop:=
 q∉bad∧0<g.k q y z
variable {bad}
lemma edge_of_pos (h:0<g.flow bad y z) : ∃ q,g.Edge bad y z q:=by
 have hs:g.step bad y z≠0:=right_ne_zero_of_mul h.ne'
 obtain ⟨q,hq,hk⟩:=Finset.exists_ne_zero_of_sum_ne_zero hs
 exact ⟨q,(Finset.mem_sdiff.mp hq).2,
  lt_of_le_of_ne (g.k_nonneg ..) (Ne.symm (right_ne_zero_of_mul hk))⟩
variable {g}
namespace Edge
variable (h:g.Edge bad y z q)
include h
lemma hit:(S.cell y).Hit (T.cell z) (log (size q)):=g.hit_of_pos h.2
lemma conj (hu:F.Unram q):IsConj (F.res (ratPlace q).arithFrob)
  ((S.cell y).g⁻¹*(T.cell z).g):=
 g.conj_of_pos hu h.2
lemma size_le:size q≤C*L:=(g.hit_bounds h.hit).2
lemma step_eq:g.step bad y z=weight q*g.k q y z:=by
 rw [step,Finset.sum_eq_single_of_mem q
  (Finset.mem_sdiff.mpr ⟨mem_primes.mpr h.size_le,h.1⟩)]
 intro p _ hp
 rcases (g.k_nonneg p y z).eq_or_lt with hk|hk
 · rw [← hk,mul_zero]
 exact (hp (g.hit_unique (g.hit_of_pos hk) h.hit)).elim
lemma flow_eq:g.flow bad y z=T.ρ z*weight q*g.k q y z:=by
 rw [flow,h.step_eq,mul_assoc]
lemma pos:0<g.flow bad y z:=by
 rw [h.flow_eq]
 exact mul_pos (mul_pos (T.pos _) (weight_pos q)) h.2
end Edge
end Geom
def Good (bad:Finset Nat.Primes) (U:ℝ) (w:Place F):Prop:=
 ∃ v:FPlace F,w = .finite v∧v.p∉bad ∧ √U<size v.p
lemma bad_cover (F:Level) (bad:Finset Nat.Primes) (U:ℝ):
  ∃ t:Finset (Place F),
   (∑ w∈t,F.mass w)≤bad.card + √U+1 ∧ ∀ w∉t,Good bad U w:=by
 classical
 let v:=insert (.infinite default) ((bad∪primes (√U)).image fun q => Place.finite (ratPlace q))
 refine ⟨v.biUnion (above F), ?_, ?_⟩
 · rw [Finset.sum_biUnion]
   · simp only [sum_above,Finset.sum_const,nsmul_eq_mul,mul_one]
     have h:v.card≤bad.card+(primes (√U)).card+1:=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right
       (Finset.card_image_le.trans (Finset.card_union_le ..)) 1)
     exact le_trans (by exact_mod_cast h) (add_le_add_left
      (add_le_add_right (card_primes (sqrt_nonneg U)) _) 1)
   · intro a _ b _ hn
     exact Finset.disjoint_left.mpr fun _ ha hb =>
      hn ((mem_above.mp ha).symm.trans (mem_above.mp hb))
 · intro w h
   have hn:w.below ℚ∉v:=
    fun hw => h (Finset.mem_biUnion.mpr ⟨_,hw,mem_above.mpr rfl⟩)
   cases w with
   | infinite w =>
     exfalso
     apply hn
     rw [Place.below_infinite,Subsingleton.elim (w.below ℚ) default]
     exact Finset.mem_insert_self ..
   | finite w =>
     rw [Place.below_finite,w.below_rat] at hn
     have:w.p∉bad∪primes (√U):=
      fun hw => hn (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
     rw [Finset.mem_union,mem_primes,not_or,not_le] at this
     exact ⟨w,rfl,this⟩
end BSD.P7.Graph
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary Mesh
variable [LinearOrder ι] [Fintype ι]
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteSpace X]
structure Station (V:Venue r I X) (i:WithBot ι) (f:Score X) where
 S:Slab I X
 start:S.Start V i
 len:0<S.len
 test:UnitCost f
lemma Station.ext {V:Venue r I X} {i:WithBot ι} {f:Score X} {a₁ a₂:Station V i f}
  (h1:a₁.S=a₂.S):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Station.mk.injEq]
 exact h1
namespace Station
variable {V:Venue r I X} {f:Score X} {i:WithBot ι}
variable (A:Station V i f)
def value:=A.S.value f
def cost (x):=charge f x/A.S.len
def rate (f:Score X) (x y:X):=
 (Chord.mk x (x⊔y)).value f
lemma cost_mono:Monotone A.cost:=
 fun _ _ h ↦ div_le_div_of_nonneg_right (A.test.mono h) A.len.le
lemma value_cost:A.value=A.cost A.S.tip-A.cost A.S.base:=
 sub_div ..
lemma bounds:A.value∈Set.Icc 0 1:=
 Chord.value_bounds A.start.le A.len A.test
lemma rate_bounds (h:UnitCost f) (x y):rate f x y∈Set.Icc 0 1:=by
 have v:=sub_nonneg.mpr (size_mono (le_sup_left (a:=x) (b:=y)))
 rcases v.eq_or_lt with e | lt
 · simp [rate,Chord.value,Chord.len,← e]
 exact Chord.value_bounds le_sup_left lt h
lemma rate_mul (x y) {m} (l:size (x⊔y)-size x=A.S.len*m):
  rate f x y*m=A.cost (x⊔y)-A.cost x:=by
 have len:=A.len
 unfold rate Chord.value Chord.len cost
 dsimp
 rcases eq_or_ne m 0 with e | ne
 · subst m
   rw [mul_zero] at l
   have eq:=eq_of_le_of_size_eq le_sup_left (sub_eq_zero.mp l).symm
   rw [← eq,mul_zero,sub_self]
 rw [l]
 field_simp
variable {M:Mesh r} (s:Stage r)
def cut:=A.S.take V s (M:=M) (i:=i)
def book (P:M.Pile i):=A.cost (A.cut s P)
omit [CompleteSpace X] in
lemma cut_union (P Q:M.Pile i):
  A.cut s (P∪Q)=A.cut s P⊔A.cut s Q:=
 A.S.take_union ..
omit [CompleteSpace X] in
lemma cut_mono:Monotone (A.cut s (M:=M)):=
 fun _ _ ↦ A.S.take_mono V s
lemma book_mono:Monotone (A.book s (M:=M)):=
 A.cost_mono.comp (A.cut_mono s)
lemma book_bound (P Q:M.Pile i):
  A.book s Q-A.book s P≤A.value:=by
 rw [A.value_cost]
 exact sub_le_sub (A.cost_mono (A.start.take_tip s Q)) (A.cost_mono (A.S.base_take ..))
variable {s} {P Q R:M.Pile i}
lemma size_sub (hp:P.OK s) (hq:Q.OK s):
  size (A.cut s Q)-size (A.cut s P)=A.S.len*(Q.mass s-P.mass s):=by
 rw [cut,mul_sub,← A.start.take_size hp,← A.start.take_size hq]; ring
lemma book_sub (hp:P.OK s) (hq:Q.OK s) (h:P⊆Q):
  A.book s Q-A.book s P≤Q.mass s-P.mass s:=by
 rw [book,book,cost,cost,← sub_div,div_le_iff₀' A.len,← A.size_sub hp hq]
 exact A.test.delta (A.cut_mono s h)
lemma size_union (hp:P.OK s) (h:Pile.OK (P∪Q) s) (d:Disjoint P Q):
  size (A.cut s (P∪Q))-size (A.cut s P)=A.S.len*Q.mass s:=by
 rw [A.size_sub hp h,Pile.mass_union s d]
 ring
lemma rate_book (hp:P.OK s) (h:Pile.OK (P∪Q) s) (d:Disjoint P Q):
  rate f (A.cut s P) (A.cut s Q)*Q.mass s=A.book s (P∪Q)-A.book s P:=by
 rw [book,A.cut_union]
 exact A.rate_mul _ _ (by rw [← A.cut_union]; exact A.size_union hp h d)
lemma rate_later (hp:P.OK s) (hq:Q.OK s) (le:P⊆Q)
  (hr:R.Down) (h:Pile.OK (Q∪R) s) (d:Disjoint Q R):
  rate f (A.cut s P) (A.cut s R)*R.mass s≤A.book s (Q∪R)-A.book s Q:=by
 have k:=h.sub (union_subset_union le Subset.rfl) (hp.down.union hr)
 have dp:=d.mono_left le
 rw [A.rate_book hp k dp]
 unfold book cost
 rw [← sub_div,← sub_div]
 refine div_le_div_of_nonneg_right (A.test.square
  (A.cut_mono s subset_union_left) (A.cut_mono s le) ?_ ?_) A.len.le
 · rw [← A.cut_union,union_right_comm P,union_eq_right.mpr le]
 · rw [A.size_union hq h d,A.size_union hp k dp]
lemma sum_rate (hp:P.OK s) {α:Type} (F:Finset α) (D:α → M.Pile i)
  (hr : ∀ a,(D a).Down) (h:Pile.OK (P∪F.biUnion D) s)
  (d:Pairwise (Function.onFun Disjoint D)) (dp : ∀ a,Disjoint P (D a)):
  ∑ a∈F,rate f (A.cut s P) (A.cut s (D a))*(D a).mass s ≤
   A.book s (P∪F.biUnion D)-A.book s P:=by
 induction F using Finset.induction_on with
 | empty => simp
 | @insert a F ne ih =>
   rw [sum_insert ne]
   rw [biUnion_insert,union_comm (D a),← union_assoc] at h ⊢
   have k:=h.sub subset_union_left (hp.down.union (Pile.down_biUnion (fun b _ ↦ hr b)))
   refine (add_le_add (A.rate_later hp k subset_union_left (hr a) h ?_) (ih k)).trans (by simp)
   rw [disjoint_union_left,disjoint_biUnion_left]
   exact ⟨dp _,fun _ m ↦ d (ne_of_mem_of_not_mem m ne)⟩
variable (L:M.Roster s i) (F:Finset r.Bin) (j:r.Bin)
def quote (l) (U:Finset (M.Site i)):=
 rate f (A.cut s (L.pads F)) (A.cut s (tag l U))
lemma quote_bounds (l U):A.quote L F l U∈Set.Icc 0 1:=
 rate_bounds A.test ..
lemma pay {U} (h:Early U):
  A.quote L F L.win U*(M.area s i*U.card) =
   A.book s (L.plus F U)-A.book s (L.pads F):=by
 rw [quote,← Pile.mass_tag s U L.win]
 exact A.rate_book (L.pads_ok F) (L.plus_ok F h) (L.disjoint_win F U)
lemma block_rate (ne:j∉F):
  ∑ a,A.quote L F (L.pad ⟨j,a⟩) (L.probe ⟨j,a⟩)*(L.pick j).p i a ≤
   A.book s (L.pads (insert j F))-A.book s (L.pads F):=by
 let D (a):=tag (L.pad ⟨j,a⟩) (L.probe ⟨j,a⟩)
 have m (a):(D a).mass s=(L.pick j).p i a:=by
  rw [Pile.mass_tag]
  exact M.area_probe s (L.fitsTime j) a
 have e:L.pads (insert j F)=L.pads F∪univ.biUnion D:=by
  rw [Roster.pads,biUnion_insert,union_comm]; rfl
 rw [e]
 apply le_trans _ (A.sum_rate (L.pads_ok F) univ D
  (fun _ ↦ Pile.down_tag _ (M.early_probe ..)) (by rw [← e]; exact L.pads_ok _) ?_ ?_)
 · simp only [m]; exact le_rfl
 · intro _ _ n; exact tag_ne (L.pad_injective.ne (by intro eq; cases eq; exact n rfl))
 · intro a
   have sub:D a⊆L.block j:=subset_biUnion_of_mem D (mem_univ a)
   rw [Roster.pads,disjoint_biUnion_left]
   exact fun _ m ↦ (L.blocks_disjoint (ne_of_mem_of_not_mem m ne)).mono_right sub
end Station
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary Mesh
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (i:WithBot ι) (b:r.Bin) (y:ℝ)
def visits:Finset (M.Site i):=M.fresh i b y \ M.initial i
lemma mem_visits {z}:z∈M.visits i b y ↔ z∈M.central i b∧M.upper z.2≤y:=by
 simp only [visits,mem_sdiff,fresh,mem_product,M.mem_young,M.mem_central]
 tauto
lemma area_sum (s:Stage r) (T:Finset (M.Site i)) (v:M.Site i → ℝ):
  areaAll s i*(𝔼 z,ind (z∈T)*v z)=M.area s i * ∑ z∈T,v z:=by
 rw [← M.area_mul,mul_assoc,expect_eq_sum_div_card,card_univ,
  mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
 simp [ind]
lemma visits_plus (s:Stage r):
  M.area s i*(M.initial i∪M.fresh i b y).card =
   M.area s i*(M.visits i b y).card+areaAll s i*r.ε:=by
 have eq:M.visits i b y∪M.initial i=M.initial i∪M.fresh i b y:=by
  ext; simp [visits]; tauto
 rw [← eq,visits,card_union_of_disjoint (sdiff_disjoint),Nat.cast_add,mul_add,M.area_initial]
end Mesh
namespace Station
variable [LinearOrder ι] [Fintype ι]
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteSpace X] {V:Venue r I X} {f:Score X} {i:WithBot ι}
 (A:Station V i f) {M:Mesh r} {s:Stage r}
 (L:M.Roster s i) (F:Finset r.Bin) (b:r.Bin)
def visit (z):=(A.S.step V s z (some (L.key F b z))).toChord
lemma visit_len (z):(A.visit L F b z).len=A.S.len*M.area s i:=
 A.start.step_len (c:=some (L.key F b z)) (L.key_ok ..)
lemma visit_pos (z):0<(A.visit L F b z).len:=by
 rw [A.visit_len]; exact mul_pos A.len (M.area_pos ..)
lemma visit_le (z):(A.visit L F b z).base≤(A.visit L F b z).tip:=
 (A.start.good (c:=some (L.key F b z)) (L.key_ok ..)).le
def change (z):=(A.visit L F b z).value f-A.value
lemma change_abs (z) : |A.change L F b z| ≤ 1:=by
 have x:=Chord.value_bounds (A.visit_le L F b z) (A.visit_pos ..) A.test
 rw [change,abs_le]
 exact ⟨by linarith [x.1,A.bounds.2],by linarith [x.2,A.bounds.1]⟩
lemma visits_le (y):
  M.area s i*(∑ z∈M.visits i b y,(A.visit L F b z).value f) ≤
   A.book s (L.plus F (M.initial i∪M.fresh i b y))-A.book s (L.pads F):=by
 rw [book,book,cost,cost,← sub_div,le_div_iff₀ A.len]
 refine le_trans ?_ (A.test.sum_le (M.visits i b y) (A.visit L F b)
  (A.cut_mono s (L.pads_sub ..)) ?_ (fun _ _ ↦ A.visit_pos ..) ?_)
 · simp_rw [A.visit_len]
   rw [← sum_mul]; exact le_of_eq (by ring)
 · intro z m
   obtain ⟨hz,hy⟩:=(M.mem_visits i b y).mp m
   exact ⟨A.cut_mono s (L.key_start ..),A.visit_le ..,A.cut_mono s (L.key_finish F _ hz hy)⟩
 · intro _ _ _ _ ne
   exact A.start.apart (L.key_ok ..) (L.key_apart F b ne)
def fresh (y):=A.quote L F L.win (M.fresh i b y)
lemma visits_mean {y} (hy:M.Point y):
  𝔼 z,ind (z∈M.visits i b y)*A.change L F b z ≤
   portion r i y*(A.fresh L F b y-A.value)+r.ε:=by
 rw [← mul_le_mul_iff_right₀ (M.areaAll_pos s i),M.area_sum]
 simp only [change,sum_sub_distrib,sum_const,nsmul_eq_mul]
 have ad:=A.book_sub (L.plus_ok F (M.early_fresh i b y))
  (L.plus_ok F ((M.early_initial i).union (M.early_fresh i b y)))
  (L.plus_mono Subset.rfl subset_union_right)
 rw [L.plus_mass,L.plus_mass,M.visits_plus,M.area_fresh s hy] at ad
 have p:=A.pay L F (M.early_fresh i b y)
 rw [M.area_fresh s hy,← fresh] at p
 have miss:M.area s i*(M.visits i b y).card≤areaAll s i*portion r i y:=by
  rw [← M.area_fresh s hy i b]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (M.area_pos ..).le
 linear_combination A.visits_le L F b y+ad-p +
  mul_le_mul_of_nonneg_left miss (sub_nonneg.mpr A.bounds.2)
end Station
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
lemma e_error {α:Type} [Fintype α] [Nonempty α] {f g:α → ℝ} {e:ℝ}
  (h : ∀ a,f a≤g a+e):
  𝔼 a,f a≤(𝔼 a,g a)+e:=by
 have x:=expect_le_expect (s:=univ) (fun a _ ↦ h a)
 rwa [expect_add_distrib,Fintype.expect_const] at x
lemma e_bound {α:Type} [Fintype α] [Nonempty α] {f:α → ℝ} {e:ℝ}
  (h : ∀ a,f a≤e):𝔼 a,f a≤e:=
 expect_le univ_nonempty (fun a _ ↦ h a)
lemma e_bin (g:r.Bin → ℝ):𝔼 j,g j=r.ε * ∑ j,g j:=by
 rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Round.ε]; ring
lemma e_past (g:Finset r.Bin → ℝ) (h : ∀ F,g F∈Set.Icc 0 1):
  𝔼 j,g (Iic j)≤(𝔼 j,g (past j))+r.ε:=by
 have eq (j:r.Bin):Iic j=insert j (past j):=by
  ext; simp [le_iff_eq_or_lt]
 simp_rw [eq]
 rw [← sub_le_iff_le_add',← expect_sub_distrib,e_bin,telescope]
 exact mul_le_of_le_one_right r.ε_pos.le (by linarith [(h ∅).1,(h univ).2])
variable [LinearOrder ι] [Fintype ι]
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteSpace X]
structure Desk (_M:Mesh r) (V:Venue r I X) (i:WithBot ι) (f:Score X) (α:Type) where
 station:α → Station V i f
 active:α → Prop
lemma Desk.ext {_M:Mesh r} {V:Venue r I X} {i:WithBot ι} {f:Score X} {α:Type} {a₁ a₂:Desk _M V i f α}
  (h1:a₁.station=a₂.station) (h2:a₁.active=a₂.active):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Desk.mk.injEq]
 exact ⟨h1,h2⟩
namespace Desk
variable {M:Mesh r} {V:Venue r I X} {i:WithBot ι} {f:Score X}
variable {α:Type} [Fintype α] [Nonempty α]
variable (D:Desk M V i f α)
def value:=𝔼 u,ind (D.active u)*(D.station u).value
def cost (A:ListPad r) (F):=
 𝔼 u,𝔼 e:Shuffle r i,
  ind (D.active u)*(D.station u).cost (M.vault (D.station u).S V e A F)
def diff (A) (j:r.Bin):=D.cost A (insert j (past j))-D.cost A (past j)
def weight (j:r.Bin):ℝ:=r.ε^j.val
def goal (A) := ∑ j,weight j*D.diff A j
lemma value_bounds:D.value∈Set.Icc 0 1:=
 e_icc fun u ↦
  ⟨mul_nonneg (ind_nonneg _) (D.station u).bounds.1,
   (mul_le_of_le_one_left (D.station u).bounds.1 (ind_le _)).trans (D.station u).bounds.2⟩
variable {s:Stage r} {A B:ListPad r}
omit [Nonempty α] in
lemma sub_cost (h:ByTime A (s.turn i)) (F G):
  D.cost A G-D.cost A F =
   𝔼 u,𝔼 e:Shuffle r i,
    ind (D.active u)*((D.station u).book s ((M.ref s h e).pads G)
     - (D.station u).book s ((M.ref s h e).pads F)):=by
 simp_rw [cost,mul_sub,Station.book,Station.cut]
 simp only [expect_sub_distrib,M.endpoint _ _ (Station.start _)]
lemma diff_bounds (h:ByTime A (s.turn i)) (j):D.diff A j∈Set.Icc 0 r.ε:=by
 rw [diff,D.sub_cost h]
 refine e_icc (fun u ↦ e_icc fun e ↦ ?_)
 let R:=M.ref s h e
 have le:=R.pads_mono (subset_insert j (past j))
 have lo:=sub_nonneg.mpr ((D.station u).book_mono s le)
 have hi:=(D.station u).book_sub (R.pads_ok _) (R.pads_ok _) le
 rw [R.mass,R.mass,sum_insert (by simp),add_sub_cancel_right] at hi
 exact ⟨mul_nonneg (ind_nonneg _) lo,(mul_le_of_le_one_left lo (ind_le _)).trans
  (hi.trans (((R.pick j).p_budget M.ok i).2.trans
   (mul_le_of_le_one_right r.ε_pos.le r.one_sub_le)))⟩
omit [Nonempty α] in
lemma sum_diff (h:ByTime A (s.turn i)) : ∑ j,D.diff A j≤D.value:=by
 unfold value diff
 rw [telescope,D.sub_cost h]
 refine expect_le_expect fun u _ ↦ e_bound fun e ↦ ?_
 exact mul_le_mul_of_nonneg_left ((D.station u).book_bound ..) (ind_nonneg _)
lemma goal_bounds (A):D.goal A∈Set.Icc 0 1:=by
 have ht:0<r.turns:=NeZero.pos _
 let t:Stage r:=⟨fun _ ↦ ⟨r.turns-1,by omega⟩⟩
 have hA:ByTime A (t.turn i):=
  fun j ↦ (A j).time_le.trans (Nat.sub_add_cancel ht).symm.le
 have lo j:=(D.diff_bounds hA j).1
 refine ⟨sum_nonneg (fun j _ ↦ mul_nonneg (pow_pos r.ε_pos _).le (lo j)),
  le_trans ?_ ((D.sum_diff hA).trans D.value_bounds.2)⟩
 exact sum_le_sum (fun j _ ↦ mul_le_of_le_one_left (lo j)
  (pow_le_one₀ r.ε_pos.le r.ε_lt.le))
omit [Nonempty α] in
lemma exists_max (n):
  ∃ A,ByTime A n ∧ ∀ B,ByTime B n → D.goal B≤D.goal A:=by
 have ne:(univ.filter fun A:ListPad r ↦ ByTime A n).Nonempty:=
  ⟨(fun _ ↦ (0,0,0)),mem_filter.mpr ⟨mem_univ _,fun _ ↦ Nat.zero_le _⟩⟩
 simpa only [mem_filter,mem_univ,true_and] using exists_max_image _ D.goal ne
def best (n):=(D.exists_max n).choose
def high (n):=D.goal (D.best n)
omit [Nonempty α] in
lemma best_ok (n):ByTime (D.best n) n:=(D.exists_max n).choose_spec.1
omit [Nonempty α] in
lemma best_le {n} (h:ByTime A n):D.goal A≤D.high n:=
 (D.exists_max n).choose_spec.2 A h
def loss (l:r.Face):=D.high (l.val+1)-D.high l
omit [Nonempty α] in
lemma loss_nonneg (l):0≤D.loss l:=
 sub_nonneg.mpr (D.best_le (fun j ↦ (D.best_ok _ j).trans (Nat.le_succ _)))
lemma sum_loss : ∑ l,D.loss l≤1:=by
 unfold loss
 rw [Fin.sum_univ_eq_sum_range (fun l ↦ D.high (l+1)-D.high l),sum_range_sub]
 exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (D.goal_bounds _).2 (D.goal_bounds _).1)
omit [Nonempty α] in
lemma diff_congr (ha:ByTime A (s.turn i)) (hb:ByTime B (s.turn i)) {j}
  (eq : ∀ l≤j,A l=B l):D.diff A j=D.diff B j:=by
 rw [diff,diff,D.sub_cost ha,D.sub_cost hb]
 refine expect_congr rfl fun _ _ ↦ expect_congr rfl fun e _ ↦ ?_
 rw [M.pads_congr ha hb e rfl (F:=insert j (past j))
   (fun l hl ↦ eq l ((mem_insert.mp hl).elim (·.le) (fun h ↦ (mem_past.mp h).le))),
   M.pads_congr ha hb e rfl (F:=past j) (fun l hl ↦ eq l (mem_past.mp hl).le)]
lemma diff_change (ha:ByTime A (s.turn i)) (hb:ByTime B (s.turn i)) {j}
  (eq : ∀ l<j,A l=B l):
  weight j*(D.diff B j-D.diff A j) ≤
   D.goal B-D.goal A+weight j*r.ε^2*2:=by
 let v:=weight j*r.ε^2
 have vn:0≤v:=mul_nonneg (pow_pos r.ε_pos _).le (sq_nonneg _)
 let extra (l:r.Bin):=if l.val=j.val+1 then v else 0
 have small : ∑ l,extra l≤v:=by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t=j.val+1 then v else 0),sum_ite_eq']
  split <;> [exact le_rfl; exact vn]
 let f (l):=weight l*D.diff B l-weight l*D.diff A l+extra l+v*D.diff A l
 have g (l):0≤extra l+v*D.diff A l:= add_nonneg (by unfold extra; split; exact vn; exact le_rfl)

   (mul_nonneg vn (D.diff_bounds ha l).1)
 calc
  _≤f j:=by unfold f; linarith [g j]
  _ ≤ ∑ l,f l:=by
   rw [← add_sum_erase _ f (mem_univ j)]
   refine le_add_of_nonneg_right (sum_nonneg (fun l hl ↦ ?_))
   rcases lt_or_gt_of_ne (mem_erase.mp hl).1 with lt|gt
   · unfold f
     rw [← D.diff_congr ha hb (j:=l) (fun k hk ↦ eq k (hk.trans_lt lt))]
     linarith [g l]
   unfold f
   have:=mul_nonneg (show 0≤weight l from (pow_pos r.ε_pos _).le) (D.diff_bounds hb l).1
   unfold extra
   split
   · rename_i h
     have le:weight l*D.diff A l≤v:=by
      unfold v weight
      rw [h,pow_succ,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (D.diff_bounds ha l).2
       (mul_pos (pow_pos r.ε_pos _) r.ε_pos).le
     linarith [mul_nonneg vn (D.diff_bounds ha l).1]
   · have le:weight l≤v:=by
      unfold v weight
      rw [← pow_add]
      change j.val<l.val at gt
      exact pow_le_pow_of_le_one r.ε_pos.le r.ε_lt.le (by omega)
     linarith [mul_le_mul_of_nonneg_right le (D.diff_bounds ha l).1]
  _≤_:=by
   unfold f goal
   rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib, ← mul_sum]
   linarith [mul_le_of_le_one_right vn ((D.sum_diff ha).trans D.value_bounds.2)]
def choice (s:Stage r):=D.best (s.face i).val
omit [Nonempty α] in
lemma strict (s:Stage r) (j):(D.choice s j).time<s.turn i:=
 Nat.lt_succ_of_le (D.best_ok (s.face i).val j)
omit [Nonempty α] in
lemma small (s:Stage r):ByTime (D.choice s) (s.turn i):=
 fun j ↦ (D.strict s j).le
lemma switch (hb:ByTime B (s.turn i)) {j}
  (eq : ∀ l<j,D.choice s l=B l):
  D.diff B j≤D.diff (D.choice s) j+(2*r.ε^2+(r.k:ℝ)^r.k*D.loss (s.face i)):=by
 have big:1≤weight j*(r.k:ℝ)^r.k:=by
  calc
   _=(r.ε*r.k)^r.k:=by rw [r.ε_mul,one_pow]
   _≤_:=by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
     (pow_le_pow_of_le_one r.ε_pos.le r.ε_lt.le j.isLt.le) (by positivity)
 have q:D.goal B-D.goal (D.choice s)≤D.loss (s.face i):=
  sub_le_sub (D.best_le hb) le_rfl
 apply le_of_mul_le_mul_left _ (show 0<weight j from pow_pos r.ε_pos _)
 linear_combination D.diff_change (D.small s) hb eq+q +
  mul_le_mul_of_nonneg_right big (D.loss_nonneg (s.face i))
variable (s:Stage r)
def fresh (b:α → r.Bin) (y:ℝ) (F):=
 𝔼 u,𝔼 e,ind (D.active u) *
  (D.station u).fresh (M.ref s (D.small s) e) F (b u) y
lemma fresh_bounds (b y F):D.fresh s b y F∈Set.Icc 0 1:=
 e_icc fun u ↦ e_icc fun _ ↦
  ⟨mul_nonneg (ind_nonneg _) ((D.station u).quote_bounds ..).1,
   (mul_le_of_le_one_left ((D.station u).quote_bounds ..).1 (ind_le _)).trans
    ((D.station u).quote_bounds ..).2⟩
def seat (hb:ByTime B (s.turn i)) (j) (t:Fin (seats r)):=
 𝔼 u,𝔼 e,let L:=M.ref s hb e
  ind (D.active u)*(D.station u).quote L (past j) (L.pad ⟨j,t⟩) (L.probe ⟨j,t⟩)
omit [Nonempty α] in
lemma seat_nonneg (hb:ByTime B (s.turn i)) (j t):0≤D.seat s hb j t:=
 expect_nonneg fun u _ ↦ expect_nonneg fun _ _ ↦
  mul_nonneg (ind_nonneg _) ((D.station u).quote_bounds ..).1
omit [Nonempty α] in
lemma seat_sum (hb:ByTime B (s.turn i)) (j):
  (∑ t,D.seat s hb j t*(B j).p i t.val)≤D.diff B j:=by
 rw [diff,D.sub_cost hb]
 simp only [seat,expect_mul,← expect_sum_comm,mul_assoc,← mul_sum]
 exact expect_le_expect fun u _ ↦ expect_le_expect fun e _ ↦
  mul_le_mul_of_nonneg_left
   ((D.station u).block_rate (M.ref s hb e) (past j) j (by simp)) (ind_nonneg _)
omit [Nonempty α] in
lemma seat_eq (hb:ByTime B (s.turn i)) (j t b y)
  (eq : ∀ l<j,D.choice s l=B l)
  (rep : ∀ u,M.probe s i (B j) t=M.fresh i (b u) y):
  D.seat s hb j t=D.fresh s b y (past j):=by
 obtain ⟨σ,hσ⟩:=M.exchange s hb ⟨j,t⟩
 refine expect_congr rfl fun u _ ↦ Fintype.expect_equiv σ _ _ (fun e ↦ ?_)
 dsimp only [Station.fresh,Station.quote,Mesh.Roster.probe]
 rw [M.pads_congr (D.small s) hb (σ e) rfl
  (F:=past j) (fun l hl ↦ eq l (mem_past.mp hl)), ← rep u]
 obtain ⟨p,w⟩:=hσ e
 change (M.ref s hb (σ e)).pads (past j)=_ at p
 rw [p,←w]
 rfl
omit [Fintype α] in
lemma replica (b:α → r.Bin) (const:i=⊥ → ∀ x y,b x=b y)
  (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
  ∃ a : Entry r, a.time ≤ s.turn i ∧ ∀ t : Fin (seats r), t.val < a.copies i → ∀ u,
   M.probe s i a t=M.fresh i (b u) (m/r.k):=by
 let a:Entry r:=(⟨s.turn i,Nat.lt_succ_of_le (s.turn_le i)⟩,
  ⟨m-1,by omega⟩,b Classical.ofNonempty)
 refine ⟨a,le_rfl,fun t ht u ↦ ?_⟩
 have hd:probeDepth s i a t=m/r.k:=by
  have fr:a.fraction=m/r.k:=by simp [Entry.fraction,a,Nat.cast_sub p]
  rw [probeDepth,Entry.depth,fr,Entry.boost,ite_eq_left ht,one_mul]
  exact mul_div_cancel_right₀ _ (s.depth_pos i).ne'
 rw [Mesh.probe,hd,Mesh.fresh]
 cases i with
 | coe _ => rfl
 | bot =>
   rw [mini,show a.width=s.ℓ from rfl,div_self s.ℓ_pos.ne',mul_one,mul_one,
    show a.bin=b u from const rfl _ _]
lemma fresh_diff (b:α → r.Bin) (const:i=⊥ → ∀ x y,b x=b y)
  (m : ℕ) (p : 0 < m) (k : m ≤ r.k) (j : r.Bin) :
  r.ε*D.fresh s b (m/r.k) (past j) ≤
   D.diff (D.choice s) j+(5*r.ε^2+(r.k:ℝ)^r.k*D.loss (s.face i)):=by
 obtain ⟨a,ha,rep⟩:=replica (M:=M) (i:=i) s b const m p k
 let B:=Function.update (D.choice s) j a
 have eq l (h:l<j):D.choice s l=B l:=(Function.update_of_ne h.ne ..).symm
 have bj:B j=a:=Function.update_self ..
 have hb:ByTime B (s.turn i):=fun l ↦ by
  obtain rfl|ne:=eq_or_ne j l
  · rwa [bj]
  unfold B
  rw [Function.update_of_ne ne.symm]
  exact D.small s l
 set v:=D.fresh s b (m/r.k) (past j)
 have hv:=D.fresh_bounds s b (m/r.k) (past j)
 have le:r.ε*(1-3*r.ε)*v≤D.diff B j:=by
  apply le_trans (mul_le_mul_of_nonneg_right (a.copies_mass M.ok i).1 hv.1)
  rw [mul_assoc,← a.copies_sum M.ok i]
  refine le_trans (sum_le_sum (fun t _ ↦ ?_)) (D.seat_sum s hb j)
  split
  · rename_i ht
    rw [D.seat_eq s hb j t b (m/r.k) eq (by rw [bj]; exact rep t ht),
     bj,Entry.p,Entry.boost,ite_eq_left ht,one_mul,mul_comm]
  exact mul_nonneg (D.seat_nonneg ..) ((B j).p_pos M.ok _ _).le
 linear_combination le+D.switch hb eq+(3*r.ε^2)*hv.2
def err:=
 6*r.ε+(r.k:ℝ)^(r.k+1)*D.loss (s.face i)
omit [Nonempty α] in
lemma err_nonneg:0≤D.err s:= add_nonneg (mul_nonneg (by norm_num) r.ε_pos.le) (mul_nonneg (by positivity) (D.loss_nonneg _))

lemma fresh_le (b:α → r.Bin) (const:i=⊥ → ∀ x y,b x=b y)
  (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
  (𝔼 j,D.fresh s b (m/r.k) (Iic j))≤D.value+D.err s:=by
 apply le_trans (e_past _ (D.fresh_bounds s b _))
 rw [e_bin,mul_sum]
 apply le_trans (add_le_add_left (sum_le_sum (fun j _ ↦ D.fresh_diff s b const m p k j)) _)
 rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,err,pow_succ _ r.k]
 linear_combination D.sum_diff (D.small s)+(5*r.ε)*r.ε_mul
variable (b:α → r.Bin)
def gain (u j e z):=
 ind (D.active u)*(ind (z∈M.central i (b u)) *
  (D.station u).change (M.ref s (D.small s) e) (Iic j) (b u) z)
omit [Nonempty α] in
lemma gain_abs (u j e z) : |D.gain s b u j e z| ≤ 1:=by
 rw [gain,abs_mul,abs_mul,abs_of_nonneg (ind_nonneg _),abs_of_nonneg (ind_nonneg _)]
 apply le_trans (mul_le_of_le_one_left (mul_nonneg (ind_nonneg _) (abs_nonneg _)) (ind_le _))
 exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (ind_le _)) ((D.station u).change_abs ..)
lemma prefix_bound (const:i=⊥ → ∀ x y,b x=b y)
  (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
  𝔼 j,𝔼 u,𝔼 e,𝔼 z,
   ind (M.upper z.2 ≤ m / r.k) * D.gain s b u j e z ≤ D.err s + r.ε := by
 let y:ℝ:=m/r.k
 have hy:=M.coarse_point m k
 calc
  _≤(𝔼 j,Mesh.portion r i y*(D.fresh s b y (Iic j)-D.value))+r.ε:=by
   apply e_error; intro j
   rw [fresh,value,← expect_sub_distrib,mul_expect]
   apply e_error; intro u
   rw [← Fintype.expect_const (ι:=Shuffle r i) (ind (D.active u)*(D.station u).value),
    ← expect_sub_distrib,mul_expect]
   apply e_error; intro e
   by_cases hu:D.active u
   · rw [ind_yes hu,one_mul,one_mul]
     apply le_trans _ ((D.station u).visits_mean (M.ref s (D.small s) e) (Iic j) (b u) hy)
     apply expect_le_expect; intro z _
     rw [gain,ind_yes hu,one_mul, ← mul_assoc,← ind_and,and_comm,M.mem_visits]
   · simp only [gain,ind_no hu,zero_mul,mul_zero,sub_self,zero_add,Fintype.expect_const]
     exact r.ε_pos.le
  _≤_:=by
   rw [← mul_expect,expect_sub_distrib,Fintype.expect_const]
   gcongr 1
   have le:=sub_le_iff_le_add'.mpr (D.fresh_le s b const m p k)
   exact (mul_le_mul_of_nonneg_left le (M.portion_bounds hy i).1).trans
    (mul_le_of_le_one_left (D.err_nonneg s) (M.portion_bounds hy i).2)
end Desk
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
private lemma lip (c) {x y} (h:x≤y):cap c x-cap c y≤y-x:=by
 linarith [cap_add c h]
namespace Cap
variable (c:ℝ) {x y:ℝ}
private def rest (ε t g x:ℝ):=
 cap c (max t x)*g+ε*ind (t≤x)
private lemma edge {t g ε:ℝ} (hg : -1≤g) (h:x≤y) (d:y-x≤ε):
  rest c ε t g x-rest c ε t g y ≤
   (cap c x-cap c y)*(ind (t≤y)*g):=by
 unfold rest
 rcases le_or_gt t x with tx|xt
 · have ty:=tx.trans h
   rw [ind_yes tx,ind_yes ty,max_eq_right tx,max_eq_right ty]; exact le_of_eq (by ring)
 rcases le_or_gt t y with ty|yt
 · rw [ind_yes ty,ind_no xt.not_ge,max_eq_left xt.le,max_eq_right ty]
   have a:=cap_anti c xt.le
   nlinarith [lip c xt.le]
 · rw [ind_no xt.not_ge,ind_no yt.not_ge,max_eq_left xt.le,max_eq_left yt.le]
   exact le_of_eq (by ring)
lemma bound (r:Round ι) {α:Type} [Fintype α] [Nonempty α]
  (hc:c≤1) (t g:α → ℝ)
  (ht : ∀ a,0<t a) (hg : ∀ a, -1≤g a)
  {B:ℝ} (hb:0≤B)
  (H : ∀ m : ℕ, 0 < m → m ≤ r.k →
   𝔼 a, ind (t a ≤ m / r.k) * g a ≤ B) :
  𝔼 a,cap c (t a)*g a≤B+r.ε:=by
 let x (m:ℕ):=(m:ℝ)/r.k
 let P (m):=𝔼 a,rest c r.ε (t a) (g a) (x m)
 have x0:x 0=0:=by simp [x]
 have x1:x r.k=1:=div_self (by exact_mod_cast r.k_pos.ne')
 have step (m:ℕ) (hm:m≤r.k):
   P 0-P m≤(cap c 0-cap c (x m))*(B):=by
  induction m with
  | zero => rw [x0]; simp
  | succ m ih =>
    have d:x (m+1)-x m=r.ε:=by simp [x,Round.ε,add_div]
    have l:x m≤x (m+1):=by linarith [r.ε_pos]
    have h:P m-P (m+1) ≤
      (cap c (x m)-cap c (x (m+1)))*(B):=by
     apply le_trans _ (mul_le_mul_of_nonneg_left (H (m+1) (by omega) hm)
      (sub_nonneg.mpr (cap_anti c l)))
     dsimp only [P]
     rw [← expect_sub_distrib,mul_expect]
     exact expect_le_expect (fun a _ ↦ edge c (hg a) l d.le)
    linear_combination ih (by omega)+h
 have first:P 0=𝔼 a,cap c (t a)*g a:=
  expect_congr rfl (fun a _ ↦ by
   rw [rest,x0,max_eq_left (ht a).le,ind_no (ht a).not_ge,mul_zero,add_zero])
 have last:P r.k≤r.ε:=by
  apply e_bound; intro a
  rw [rest,x1,cap,max_eq_right (sub_nonpos.mpr (hc.trans (le_max_right ..))),
   zero_mul,zero_add]
  exact mul_le_of_le_one_right r.ε_pos.le (ind_le _)
 rw [← first]
 have le:=step r.k le_rfl
 rw [x1] at le
 nlinarith [r.ε_pos,lip c (show (0:ℝ)≤1 from zero_le_one)]
end Cap
open P2 SharedCat Primary
lemma Desk.estimate [LinearOrder ι] [Fintype ι]
  {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X] {M:Mesh r} {V:Venue r I X} {f:Score X} {i:WithBot ι}
  {α:Type} [Fintype α] [Nonempty α]
  (D:Desk M V i f α) (s:Stage r) (b:α → r.Bin)
  (const:i=⊥ → ∀ x y,b x=b y) {c:ℝ} (hc:c≤1):
  𝔼 u,𝔼 j,𝔼 e,𝔼 z,
   cap c (M.upper z.2)*D.gain s b u j e z≤(D.err s+r.ε)+r.ε:=by
 have x:=Cap.bound c r (α:=r.Bin×α×Shuffle r i×M.Site i) hc
  (fun w ↦ M.upper w.2.2.2.2)
  (fun w ↦ D.gain s b w.2.1 w.1 w.2.2.1 w.2.2.2)
  (fun _ ↦ M.upper_pos _)
  (fun _ ↦ (abs_le.mp (D.gain_abs ..)).1)
  (add_nonneg (D.err_nonneg s) r.ε_pos.le)
 simp only [e_prod (α:=r.Bin),e_prod (α:=α),e_prod (α:=Shuffle r i)] at x
 rw [expect_comm]
 exact x (D.prefix_bound s b const)
end BSD.H.Restrict.Geo
end
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.H.Model
open Ink P2 Count NumberField Filter
variable {σ:Scale}
abbrev DeskCell (p:Nat.Primes) (K:Type) [Field K] (c:Coords σ) (n:ℕ):=
 Work (Ink p) K (c n)
abbrev Lines (K:Type) [Field K] (c:Coords σ) (L:Type) [Field L] (d:Coords σ):=
 ∀ n,(c n → 𝓞 K) →+ (d n → 𝓞 L)
abbrev Job (p:Nat.Primes) (K:Type) [Field K] (c:Coords σ):=
 ∀ n,ℝ → Submodule (Ink p) (DeskCell p K c n)
variable (K:Type) [Field K] [NumberField K] (c:Coords σ) (p:Nat.Primes)
lemma digits_dies (x:ℝ) (n:ℕ):Dies p (digits K c p x n):=
 Dies.pi fun _ => Dies.pi fun _ => Dies.zmod ..
def printCell (x:ℝ) (n:ℕ):DeskCell p K c n →ₗ[Ink p] Bits p (digits K c p x n):=
 Work.encode (Ink p) K _ ((pRadix σ p x) n)
lemma print_surj (x:ℝ) (n:ℕ):Function.Surjective (printCell K c p x n):=
 Work.encode_surj _ _ _ _
variable {K c p}
 {L:Type} [Field L] [NumberField L] {d:Coords σ}
 {x y:ℝ}
lemma print_lines (p:Nat.Primes) (e:Lines K c L d) (h:x≤y) (n) (z):
  printCell L d p x n (Work.act (Ink p) (e n) z) =
   Bits.map p (dMap K c L d p h e n) (printCell K c p y n z):=Work.encode_act ..
namespace Job
variable {U V W:Job p K c} {U':Job p L d}
def Sub (U V:Job p K c):Prop := ∀ᶠ n in σ.f, ∀ r∈belt p,U n r≤V n r
omit [NumberField K] in
lemma Sub.of_le (h:U≤V):Sub U V:=Eventually.of_forall fun _ _ _ => h _ _
def pull (e:Lines K c L d) (U:Job p L d):Job p K c:=
 fun n r => (U n r).comap (Work.act _ (e n))
omit [NumberField K] in
lemma pull_id (U:Job p K c):pull (K:=K) (c:=c) (fun _ => .id _) U=U:=by
 funext n r; ext; rw [pull,Submodule.mem_comap,Work.act_id]
def Presents (U:Job p K c) (f:Trace p (digits K c p x)):Prop:=
 ∀ᶠ n in σ.f, ∀ r∈belt p,(f.ker n r).comap (printCell K c p x n)=U n r
variable {f g:Trace p (digits K c p x)}
lemma Presents.top:Presents ⊤ (.empty (digits_dies K c p x)):=
 Eventually.of_forall fun _ _ _ => by rw [Trace.ker_empty,Submodule.comap_top]; rfl
lemma Presents.inf (hf:Presents U f) (hg:Presents V g):
  Presents (U⊓V) (f.concat g):=by
 filter_upwards [hf,hg] with n h k r hr
 rw [Trace.ker_concat,Submodule.comap_inf,h r hr,k r hr]
 rfl
lemma Presents.ker_sub (hf:Presents U f) (hg:Presents V g) (h:U.Sub V):
  ∀ᶠ n in σ.f, ∀ r∈belt p,f.ker n r≤g.ker n r:=by
 filter_upwards [hf,hg,h] with n hf hg h r hr
 have k:=h r hr
 rw [← hf r hr, ← hg r hr] at k
 intro z
 obtain ⟨z,rfl⟩:=print_surj K c p x n z
 exact @k z
lemma Presents.pull {f:Trace p (digits L d p x)} (hf:Presents U' f)
  (e:Lines K c L d) (h:x≤y):
  Presents (pull e U') (f.comp (digits_dies K c p y) (dMap K c L d p h e)):=by
 filter_upwards [hf] with n hf r hr
 rw [Trace.ker_comp,Job.pull, ← hf r hr]
 ext
 simp only [Submodule.mem_comap,print_lines p e h]
lemma Presents.raise (hf:Presents U f) (h:x≤y):
  Presents U (f.comp (digits_dies K c p y) (dMap K c K c p h fun _ => .id _)):=by
 simpa only [pull_id] using hf.pull (K:=K) (c:=c) (fun _ => .id _) h
def Valid (U:Job p K c) (t x:ℝ):Prop:=
 ∃ f:Trace p (digits K c p x),f.Cap t∧U.Presents f
def Finishes (U:Job p K c) (t:ℝ):Prop := ∃ x,Valid U t x
variable {t:ℝ}
lemma Valid.top:Valid (⊤:Job p K c) t x:=⟨_,Trace.cap_empty _ _,.top⟩
lemma Valid.inf:U.Valid t x → V.Valid t x → Valid (U⊓V) t x:=by
 rintro ⟨f,h,hf⟩ ⟨g,k,hg⟩
 exact ⟨_,(Trace.cap_concat _ _ _).mpr ⟨h,k⟩,hf.inf hg⟩
lemma Valid.iInf {ι:Type*} [Finite ι] {U:ι → Job p K c} (h : ∀ i,Valid (U i) t x):
  Valid (⨅ i,U i) t x:=by
 classical
 let:=Fintype.ofFinite ι
 rw [← Finset.inf_univ_eq_iInf]
 exact Finset.inf_induction (p:=fun u => Valid u t x) Valid.top
  (fun _ h _ => Valid.inf h) (fun i _ => h i)
lemma Valid.mono (h : Valid U t x) {s} (hs : t ≤ s) : Valid U s x :=
 let ⟨f,c,hf⟩:=h; ⟨f,c.mono hs,hf⟩
lemma Valid.raise (h:Valid U t x) (he:x≤y):Valid U t y:=by
 obtain ⟨_,c,hf⟩:=h
 exact ⟨_,c,hf.raise he⟩
lemma Valid.pull (h:Valid U' t x) (e:Lines K c L d):Valid (pull e U') t x:=by
 obtain ⟨_,c,hf⟩:=h
 exact ⟨_,c,hf.pull e le_rfl⟩
lemma Valid.finishes (h:Valid U t x):U.Finishes t:=⟨_,h⟩
lemma Finishes.eventually (h:U.Finishes t) : ∀ᶠ x in atTop,Valid U t x:=
 (eventually_ge_atTop h.choose).mono fun _ hx => h.choose_spec.raise hx
lemma Finishes.mono (h : U.Finishes t) {s} (hs : t ≤ s) : U.Finishes s :=
 ⟨_,h.choose_spec.mono hs⟩
lemma Finishes.pull (h:U'.Finishes t) (e:Lines K c L d):Finishes (pull e U') t:=
 ⟨_,h.choose_spec.pull e⟩
lemma Finishes.top:Finishes (⊤:Job p K c) t:=⟨0,.top⟩
lemma Finishes.inf (h:U.Finishes t) (k:V.Finishes t):Finishes (U⊓V) t:=
 let ⟨_,hf,hg⟩:=(h.eventually.and k.eventually).exists; ⟨_,hf.inf hg⟩
lemma Finishes.iInf {ι:Type*} [Finite ι] {U:ι → Job p K c} (h : ∀ i,Finishes (U i) t):
  Finishes (⨅ i,U i) t:=
 let ⟨_,hv⟩:=(eventually_all.mpr fun i => (h i).eventually).exists
 ⟨_,Valid.iInf hv⟩
def Splice (U V:Job p K c) (s:ℝ):Prop:=
 ∀ᶠ n in σ.f, ∀ r∈belt p, ∀ z,shade p (σ.k n*r*s)•z∈U n r ↔ z∈V n r
lemma splice_iff (hf:Presents U f) (hg:Presents V g) (s:ℝ):
  Splice U V s ↔ ∀ᶠ n in σ.f, ∀ r∈belt p, ∀ z,
   shade p (σ.k n*r*s)•z∈f.ker n r ↔ z∈g.ker n r:=by
 refine eventually_congr ?_
 filter_upwards [hf,hg] with n hf hg
 refine forall_congr' fun r => forall_congr' fun hr => ?_
 rw [← hf r hr, ← hg r hr]
 simp only [Submodule.mem_comap,map_smul]
 conv => rhs; rw [(print_surj K c p x n).forall]
lemma splice_shift (hf:Presents U f) (hg:Presents V g) (h:Splice U V t):
  ∀ᶠ n in σ.f, ∀ r∈belt p,f.ker n r⊓(Trace.full f.dies t).ker n r =
   (g.shift t).ker n r:=by
 filter_upwards [(splice_iff hf hg t).mp h] with n h r hr
 rw [Trace.ker_full _ _ _ hr,Trace.ker_shift _ _ _ hr]
 ext
 rw [Submodule.mem_inf,mem_slide_top,mem_slide]
 constructor
 · rintro ⟨hz,_,rfl⟩
   exact ⟨_,(h r hr _).mp hz,rfl⟩
 · rintro ⟨_,hz,rfl⟩
   exact ⟨(h r hr _).mpr hz,_,rfl⟩
structure Steep (U:ℝ → Job p K c) (τ C:ℝ):Prop where
 valid {t x:ℝ}:0≤t → τ+C*t<x → Valid (U t) t x
 anti {s t : ℝ} : 0 ≤ s → s ≤ t → Sub (U t) (U s)
 splice {s t : ℝ} : 0 ≤ s → 0 ≤ t → Splice (U (s+t)) (U t) s
variable {T:ℝ → Job p K c} {τ C:ℝ}
lemma Steep.finishes (h:Steep T τ C) (ht:0≤t):Finishes (T t) t:=
 (h.valid ht (lt_add_one _)).finishes
lemma Steep.mono (h:Steep T τ C) {τ' C'} (hτ:τ≤τ') (hc:C≤C'):Steep T τ' C':=
 { h with valid:=fun ht hx =>
    h.valid ht ((add_le_add hτ (mul_le_mul_of_nonneg_right hc ht)).trans_lt hx) }
lemma Steep.iInf {ι:Type*} [Finite ι] {U:ι → ℝ → Job p K c} (h : ∀ i,Steep (U i) τ C):
  Steep (fun t => ⨅ i,U i t) τ C where
 valid ht hx:=Valid.iInf fun i => (h i).valid ht hx
 anti hs ht:=by
  filter_upwards [eventually_all.mpr fun i => (h i).anti hs ht] with n hn r hr
  simp only [iInf_apply]
  exact iInf_mono fun i => hn i r hr
 splice hs ht:=by
  filter_upwards [eventually_all.mpr fun i => (h i).splice hs ht] with n hn r hr z
  simp only [iInf_apply,Submodule.mem_iInf]
  exact forall_congr' fun i => hn i r hr z
section stencil
structure Stencil (p:Nat.Primes) (D:Type) [AddCommGroup D] where
 ι:Type
 [finite:Finite ι]
 row:ι → DRow p D
 l:ι → ℝ
 u:ι → ℝ
noncomputable instance projection2222L236p1:BsdAux.TypeOf (@Stencil.finite) := @Stencil.finite
namespace Stencil
variable {D:Type} [AddCommGroup D] (S:Stencil p D)
def layer (t:ℝ):Profile p D:={ S with d:=fun _ => t }
@[simp] lemma cap_layer (t):(S.layer t).Cap t:=fun _ => le_rfl
lemma mem_layer {k r:ℝ} {z:Bits p D}:
  z∈(S.layer t).ker k r ↔
   ∀ i,r∈Set.Ioc (S.l i) (S.u i) → z∈(S.row i).ker (k*r*t):=
 Profile.mem_ker ..
lemma anti {k r s:ℝ} (hk:0≤k) (hr:0≤r) (h:s≤t):
  (S.layer t).ker k r≤(S.layer s).ker k r:=by
 intro z hz
 rw [mem_layer] at hz ⊢
 exact fun i hi => DRow.ker_anti _ (mul_le_mul_of_nonneg_left h (mul_nonneg hk hr)) (hz i hi)
lemma splice {k r s : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hs : 0 ≤ s) (z : Bits p D) :
  shade p (k*r*s)•z∈(S.layer (s+t)).ker k r ↔ z∈(S.layer t).ker k r:=by
 simp only [mem_layer,mul_add,DRow.shift _ (mul_nonneg (mul_nonneg hk hr) hs)]
end Stencil
abbrev Pattern (p:Nat.Primes) (K:Type) [Field K] [NumberField K] (c:Coords σ) (x:ℝ):=
 ∀ n,Stencil p (digits K c p x n)
def Pattern.showAt (S:Pattern p K c x) (t:ℝ):Trace p (digits K c p x):=
 ⟨fun n => (S n).layer t,digits_dies K c p x,t,Eventually.of_forall fun n => (S n).cap_layer _⟩
lemma Pattern.cap (S:Pattern p K c x) (t:ℝ):(S.showAt t).Cap t:=
 Eventually.of_forall fun n => (S n).cap_layer _
lemma steep_pattern (hc:0≤C) (S : ∀ x,Pattern p K c x)
  (h : ∀ {x t:ℝ},0≤t → τ+C*t<x → Presents (T t) ((S x).showAt t)):
  Steep T τ C where
 valid ht hx:=⟨_,Pattern.cap _ _,h ht hx⟩
 anti {s t} hs ht:=by
  have hx:=lt_add_one (τ+C*t)
  have hsx:=lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left ht hc) τ) hx
  filter_upwards [h (hs.trans ht) hx,h hs hsx] with n ht' hs' r hr
  rw [← ht' r hr, ← hs' r hr]
  exact Submodule.comap_mono ((S _ n).anti (Nat.cast_nonneg _) (belt_pos _ hr).le ht)
 splice {s t} hs ht:=by
  have hx:=lt_add_one (τ+C*(s+t))
  have htx:=lt_of_le_of_lt (add_le_add_right
   (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) hc) τ) hx
  refine (splice_iff (h (add_nonneg hs ht) hx) (h ht htx) s).mpr ?_
  exact Eventually.of_forall fun n _ hr z => (S _ n).splice
   (Nat.cast_nonneg _) (belt_pos _ hr).le hs z
end stencil
end Job
end CurveBSD.BSD.H.Model
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
open Real Finset
open scoped Topology
structure Reel where
 a:ℝ
 Label:Type
 [many:Nontrivial Label]
 A:ℕ → Type
 [fin (n):Fintype (A n)]
 order (n):A n ≃ Fin (Fintype.card (A n))
 J (x:Label) (n):Matrix (A n) (A n) Qbar
namespace Reel
noncomputable instance projection1940L38p1:BsdAux.TypeOf (@many) := @many
noncomputable instance projection1940L38p2:BsdAux.TypeOf (@fin) := @fin
variable (r:Reel)
def card (n):=Fintype.card (r.A n)
def num {n} (u:r.A n):=(r.order _ u).val
abbrev EndMat := ∀ n,Matrix (r.A n) (r.A n) Qbar
variable (σ F)
def Pick (y:ℝ) {n} (u:r.A n):=
 1≤y∨r.num u < ⌊(σ.k n:ℝ)*(r.a*y)⌋₊
def head (x:r.Label) (y:ℝ):r.EndMat:=
 fun n ↦ .of fun u v ↦ if r.Pick σ y u then r.J x n u v else 0
def Costs (x:r.Label) (y s:ℝ):=Allowed σ F s (r.head σ x y)
structure Good:Prop where
 pos:0<r.a
 card:Tendsto (fun n ↦ (r.card n:ℝ)/σ.k n) σ.f (𝓝 r.a)
 allow (x : r.Label) : ∃ s : ℝ, 0 ≤ s ∧ Allowed σ F s (r.J x)
 unit (x:r.Label) : ∀ᶠ n in σ.f,(r.J x n).det≠0
 free {ι:Type} [Fintype ι] (p:ι → r.Label) (y:ι → ℝ) (hp:Function.Injective p)
   (hy:0≤y) (hs : ∑ i,y i<1):
  ∀ᶠ n in σ.f, ∀ z:ι → r.A n → Qbar, ∃ c:r.A n → Qbar,
   ∀ i u,r.Pick σ (y i) u → (r.J (p i) n).mulVec c u=z i u
def Unimodular (p:Nat.Primes):=
 ∀ x, ∀ᶠ n in σ.f, ∀ w:AbsPlace,w.base = .finite (ratPlace p) →
  w.abs (r.J x n).det=1
def Contact {E:Level} (v:FPlace E) (j:ℕ) (x x':r.Label):=
 ∀ ε:ℝ,0<ε →
  ∀ᶠ n in σ.f, ∀ w:AbsPlace,w.res E = .finite v → ∀ u z,
   w.abs ((r.J x n*(r.J x' n)⁻¹) u z) ≤
    σ.rad n ε*exp (- (j:ℝ)*logPeriod v.p*((r.num z:ℝ)-r.num u))
end Reel
abbrev Sticker:=Finset Qbar
namespace Sticker
variable (s:Sticker)
def Valid (F:Level):Prop:=
 (∀ x∈s,x∈F.toIntermediateField) ∧
 ∃ E:Level,E.toIntermediateField≤IntermediateField.adjoin ℚ s
def degree:=Module.finrank ℚ (IntermediateField.adjoin ℚ (s:Set Qbar))
def price (k:ℕ):ℝ:=(2+s.degree+(s.card:ℝ))^k*(1 + ∑ x∈s,hgt x)
end Sticker
structure Loom (ι:Type) (c:Coords σ) where
 reel:ι → Reel
 e (n:ℕ):c n ≃ ∀ i,(reel i).A n
namespace Loom
variable {ι:Type} {c:Coords σ} (l:Loom ι c)
abbrev Mats := ∀ i,(l.reel i).EndMat
def tensor [Fintype ι] (J:l.Mats):Mat c c:=
 fun n ↦ .of fun u v ↦ ∏ i,J i n (l.e n u i) (l.e n v i)
def solo [Fintype ι] (i:ι) (M:(l.reel i).EndMat):Mat c c:=
 l.tensor (Function.update 1 i M)
abbrev ink (F:Level):Ink ι where
 Color:=F.G
 Label i:=(l.reel i).Label
abbrev Pattern (F:Level):=Blob (l.ink F)
def Good (F:Level) := ∀ i,(l.reel i).Good σ F
def Match (a b:l.Pattern F) (g g':F.G):=
 (g∈a.tint ↔ g'∈b.tint) ∧
 (g∈a.tint → a.labels g=b.labels g')
def Settles (s:Sticker) (a:l.Pattern F):=
 ∀ z z':GQ,(∀ x∈s,z x=z' x) → l.Match a a (F.res z) (F.res z')
def Resolved {E:Level} (h:E≤F) (a:l.Pattern F):=
 ∀ g g':F.G,Level.restr h g=Level.restr h g' → l.Match a a g g'
def reach (k:ℝ):ℝ:=1/max 1 k
def Costs (a:l.Pattern F) (s:ι → ℝ):=
 0 ≤ s ∧ ∀ g ∈ a.tint, ∀ i,
  (l.reel i).Costs σ F (a.paint i g) (reach (a.k i)) (s i)
def bill [Fintype ι] (a:l.Pattern F) (W price:ℝ) (s:ι → ℝ):=
 exp a.B.y*((W + ∑ i,s i)+price*a.B.h/a.B.len)
variable {E:Level}
inductive Jump (h:E≤F) (v:FPlace E) (a b:l.Pattern F):ℝ → Prop
| translate
   (box:b.B=a.B.trans (logPeriod v.p))
   (agree : ∀ g g',Level.restr h g'=Level.restr h g*v.frobOver ℚ → l.Match a b g g'):
   Jump h v a b (exp a.B.x*a.B.h*logPeriod v.p)
| change
   (i:ι) (j:ℕ) (hj:0<j) (hk:0<a.k i)
   (hh:a.k i*a.B.h≤(l.reel i).a)
   (box:b.B=a.B)
   (tint:b.tint=a.tint)
   (agree : ∀ i',i'≠i → a.paint i'=b.paint i')
   (contact : ∀ g∈a.tint,
    (l.reel i).Contact σ (Level.restr h g•v) j (a.paint i g) (b.paint i g)):
   Jump h v a b (exp a.B.x*((l.reel i).a/a.k i)*(j*logPeriod v.p))
variable [Fintype ι]
structure Reserve {X:Type*} [CompleteLattice X]
  (e:Effects X (FPlace F)) (g:Layout (l.ink F) X)
  (B:FreqBox) (W:ℝ) (r:Option Level → ℝ) where
 κ (v:FPlace F) (d:ℝ):ℝ
 nn (v:FPlace F) {d} (hd:0≤d):0≤κ v d
 total (T:Finset (FPlace F)) (d:FPlace F → ℝ) (hd:0≤d):
  ∑ v∈T,F.mass (.finite v)*κ v (d v)≤B.bound .all r W/W
 similar {E:Level} (h:E≤F) (v:FPlace F) (v':FPlace E)
   (hv:Level.below h (.finite v) = .finite v')
   (hu:E.Unram v.p)
   (hm : ∀ i,(l.reel i).Unimodular σ v.p)
   {a b:l.Pattern F} (ha:a.OK W) (hb:b.OK W) (hk:b.k=a.k)
   (hra:l.Resolved h a) (hrb:l.Resolved h b)
   {α} (hj:l.Jump h v' a b α)
   (hbox:a.B=B)
   {η} (hp:0≤η) (hη:4*κ v α≤α*η^2):
  e.similar (g.simplex a) (g.simplex b) v α η
structure Thread (r:Option Level → ℝ) (k:ℕ) (w:World σ F) (W:ℝ)
  (e:Effects (Subobject (w.tape c W))ᵒᵈ (FPlace F))
  (g:Layout (l.ink F) (Subobject (w.tape c W))ᵒᵈ):Prop where
 good:g.Good W
 col (x:F.G) {B:FreqBox} (hB:B.μ≤W):
  (g.col x B).ofDual=w.box c W B x
 single (x:F.G) {B:FreqBox} (hB:B.μ≤W)
   (p:(l.ink F).Labels) (i:ι) {y:ι → ℝ} (hy:Cube y) (hy' : ∀ i',i'≠i → y i'=1)
   {V} (hV:W≤V) (hs:(l.reel i).Costs σ F (p i) (y i) (V-W)):
  (g.rect x B p y).ofDual=(w.box c V B x).pull
   (w.through W V (l.solo i ((l.reel i).head σ (p i) (y i))))
 cheap {a:l.Pattern F} (ha:a.OK W)
   {t:Sticker} (ht:t.Valid F) (hd:l.Settles t a)
   {s} (hs:l.Costs a s):
  e.cheap (g.simplex a) (l.bill a W (t.price k) s)
 kernel {B:FreqBox} (h:B.μ≤W):Nonempty (l.Reserve e g B W r)
end Loom
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
abbrev World.Display (w:World σ F) (c:Coords σ) (W:ℝ):=
 Effects (Subobject (w.tape c W))ᵒᵈ (FPlace F)
structure World.Displays (w:World σ F) (r:Option Level → ℝ) (k:ℕ)
  {c:Coords σ} {W:ℝ} (e:w.Display c W):Prop where
 weight (v):e.weight v=F.mass (.finite v)
 jump (v):e.jump v=logPeriod v.p
 stencil {ι:Type} [Fintype ι] {l:Loom ι c} (hl:l.Good F):
  ∃ g,l.Thread r k w W e g
structure Addenda where
 tests:(r:Option Level → ℝ) → ∀ {σ F},World σ F → Coords σ → ℝ → Prop
 support : ∀ {σ:ℕ → Scale} {F:ℕ → Level}
  (w : ∀ n,World (σ n) (F n)) (c : ∀ n,Coords (σ n)) (W:ℝ),
  Rider (fun n ↦ Subobject ((w n).tape (c n) W))
def Fitted (σ:Scale):=
 ∃ (u:Factorial) (d:ℕ) (c:ℚ),0<d∧0<c∧σ=u.scale d c
namespace Addenda
variable (a:Addenda)
def At (r:Option Level → ℝ) (W:ℝ):=
 ∃ k:ℕ, ∀ (σ:ℕ → Scale) (F:ℕ → Level) (c : ∀ n,Coords (σ n)),
  (∀ n,Fitted (σ n)) → Tendsto F atTop atTop →
  (∀ n,cap (F n) (c n)=1) →
  ∃ (w : ∀ n,World (σ n) (F n)) (e : ∀ n,(w n).Display (c n) W),
   (∀ n,(w n).Good∧(w n).Displays r k (e n)∧a.tests r (w n) (c n) W) ∧
   Criterion W e (a.support w c W)
def Package := ∃ r,0≤r ∧ ∀ N:ℕ,0<N → a.At r N
end Addenda
end BSD.P2.Primary
end CurveBSD
end
namespace CurveBSD.BSD.P2
open IntermediateField
open scoped Classical
namespace Primary.Sticker
variable (s t:Sticker)
abbrev K:=IntermediateField.adjoin ℚ (s:Set Qbar)
abbrev Emb:=s.K →ₐ[ℚ] Qbar
def equal (g h:GQ):IntermediateField ℚ Qbar :=
 { carrier:={x | g x=h x}
 , add_mem':=by simp; intros; simp_all
 , mul_mem':=by simp; intros; simp_all
 , inv_mem':=by simp
 , algebraMap_mem':=by simp }
local instance fd:FiniteDimensional ℚ s.K:=
 finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
lemma card_emb:Nat.card s.Emb=s.degree:=
 Nat.card_eq_fintype_card.trans (AlgHom.card ..)
lemma extend (i:s.Emb) : ∃ g:GQ, ∀ x:s.K,g x=i x:=by
 obtain ⟨g,h⟩:=(Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ Qbar).surjective
  (i.liftNormal Qbar)
 change g.toAlgHom=_ at h
 refine ⟨g,fun x ↦ ?_⟩
 change g.toAlgHom _=_
 rw [h]
 exact i.liftNormal_commutes Qbar x
lemma agree (g h:GQ) (he : ∀ x∈s,g x=h x):
  s.K≤equal g h:=
 adjoin_le_iff.mpr he
lemma degree_code {α:Type*} [Finite α] (f:GQ → α)
  (hf : ∀ g h,f g=f h → ∀ x∈s,g x=h x):
  s.degree≤Nat.card α:=by
 choose b hb using s.extend
 rw [← card_emb]
 refine Nat.card_le_card_of_injective (f∘b) ?_
 intro i j e
 ext x
 rw [← hb, ← hb]
 exact s.agree _ _ (hf _ _ e) x.property
lemma degree_union:
  degree (s ∪ t) ≤ s.degree * t.degree := by
 rw [degree,Finset.coe_union,adjoin_union]
 exact finrank_sup_le ..
def normal:FiniteGaloisIntermediateField ℚ Qbar where
 toIntermediateField:=normalClosure ℚ s.K Qbar
 isGalois:=by infer_instance
def hull (F:Level):Level where
 field:=F.field⊔s.normal
 isTotallyComplex:=by
  let:Algebra F (F.field⊔s.normal:FiniteGaloisIntermediateField ℚ Qbar):=
   (inclusion le_sup_left).toAlgebra
  exact NumberField.isTotallyComplex_of_algebra F _
variable (F:Level)
lemma hull_eq:(s.hull F).toIntermediateField =
  F.toIntermediateField⊔normalClosure ℚ s.K Qbar:=rfl
lemma le_hull : F ≤ s.hull F := by rw [Level.le_iff,hull_eq]; exact le_sup_left
lemma hull_mem {x} (hx:x∈s):x∈(s.hull F).toIntermediateField:=by
 have:s.K≤(s.hull F).toIntermediateField:=by
  rw [hull_eq]; exact s.K.le_normalClosure.trans le_sup_right
 exact this (subset_adjoin ℚ _ hx)
lemma res_hull {g h:GQ} (he:F.res g=F.res h)
  (hc : ∀ i:s.Emb, ∀ x,g (i x)=h (i x)):
  (s.hull F).res g=(s.hull F).res h:=by
 suffices le:(s.hull F).toIntermediateField≤equal g h by
  refine AlgEquiv.ext (fun x ↦ Subtype.ext ?_)
  rw [Level.coe_res,Level.coe_res]
  exact le x.property
 rw [hull_eq]
 refine sup_le ?_ (normalClosure_le_iff.mpr ?_)
 · intro x hx
   exact (F.coe_res g ⟨x,hx⟩).symm.trans (by rw [he,F.coe_res])
 · intro i x hx
   obtain ⟨y,rfl⟩:=hx
   exact hc i y
lemma fix_hull (g:GQ) (hg:F.res g=1)
  (fix : ∀ b:GQ, ∀ x∈s,(b⁻¹*g*b) x=x):
  (s.hull F).res g=1:=by
 rw [← map_one (s.hull F).res]
 refine s.res_hull F (by rw [hg,map_one]) (fun i x ↦ ?_)
 obtain ⟨b,hb⟩:=s.extend i
 rw [← hb]
 apply b.symm.injective
 change (b⁻¹*g*b) x=b.symm (b x)
 rw [b.symm_apply_apply]
 exact s.agree _ 1 (fix b) x.property
end Primary.Sticker
namespace Level
variable (F:Level)
open Primary
def spark:Qbar:=
 (Field.exists_primitive_element ℚ F).choose
lemma spark_mem:F.spark∈F.toIntermediateField:=
 (Field.exists_primitive_element ℚ F).choose.property
lemma spark_le {K:IntermediateField ℚ Qbar} (h:F.spark∈K):
  F.toIntermediateField≤K:=by
 let i:=F.toIntermediateField.val
 have le:⊤≤K.comap i:=by
  refine (Field.exists_primitive_element ℚ F).choose_spec.ge.trans ?_
  rw [adjoin_simple_le_iff]
  exact h
 intro x hx
 exact le (show (⟨x,hx⟩:F)∈(⊤:IntermediateField ℚ F) from trivial)
lemma spark_res (g h:GQ) (he:g F.spark=h F.spark):F.res g=F.res h:=by
 have le:F.toIntermediateField≤Sticker.equal g h:=F.spark_le he
 refine AlgEquiv.ext (fun x ↦ Subtype.ext ?_)
 rw [coe_res,coe_res]
 exact le x.property
end Level
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil} {F:Level}
open Primary Finset
section
variable (P) (x:P.Point)
def stamp:Sticker:=
 insert (P.x0 x) (insert (P.y0 x) (univ.image (P.g0 x)))
lemma stamp_card:(P.stamp x).card≤P.deg+2:=
 (card_insert_le ..).trans (Nat.add_le_add_right
  ((card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)) _)
lemma stamped:P.Based x F ↔ ∀ z∈P.stamp x,z∈F.toIntermediateField:=by
 simp [stamp]
 exact ⟨fun h ↦ ⟨h.x0,h.y0,h.g0⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩
lemma based_stamp (F):P.Based x ((P.stamp x).hull F):=
 (P.stamped x).mpr (fun _ ↦ (P.stamp x).hull_mem F)
def inkCost:=1+P.lLoss+(1+(univ.sup P.start:ℕ):ℝ)*P.deg
lemma inkCost_pos:0<P.inkCost:=by unfold inkCost; have:=P.lLoss_nonneg; positivity
lemma stamp_height {z} (hz:z∈P.stamp x):
  hgt z≤P.inkCost*(1+P.ht x):=by
 have h:=P.ht_nonneg' x
 have d:=P.lLoss_nonneg
 let s:=1+(univ.sup P.start:ℕ)
 suffices hgt z≤P.lLoss+(s:ℝ)*(P.deg*P.ht x) by
  refine this.trans ?_
  rw [inkCost]
  push_cast [s]
  linarith [mul_nonneg d h,show (0:ℝ)≤(univ.sup P.start:ℕ)*(P.deg:ℝ) by positivity]
 simp only [stamp,mem_insert,mem_image] at hz
 rcases hz with rfl|rfl|⟨g,_,rfl⟩
 · rw [← P.deg_mul_ht]
   exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ s by simp [s])).trans
    (le_add_of_nonneg_left d)
 · have:hgt (P.y0 x)=0:=by rcases P.y0_cases x with h|⟨_,h⟩ <;> simp [h]
   rw [this]
   positivity
 · refine (P.g0_hgt x g).trans (add_le_add le_rfl ?_)
   apply mul_le_mul_of_nonneg_right _ (by positivity)
   have : P.start g ≤ s := (le_sup (f := P.start) (mem_univ g)).trans (Nat.le_add_left ..)
   exact_mod_cast this
end
variable {g g':GQ} {x y y':P.Point}
lemma Moves.stamp (m:P.Moves g x y) (n:P.Moves g' x y):
  ∀ z∈P.stamp x,g z=g' z:=by
 simp [Pencil.stamp, ← m.x0, ← n.x0, ← m.y0, ← n.y0, ← m.g0, ← n.g0]
lemma Moves.of_stamp (m:P.Moves g x y) (n:P.Moves g' x y') (h:P.IsFull)
  (he : ∀ z∈P.stamp x,g z=g' z):y=y':=by
 apply h.point_ext
 · rw [m.x0,n.x0]; exact he _ (by simp [Pencil.stamp])
 · rw [m.y0,n.y0]; exact he _ (by simp [Pencil.stamp])
 · intro i
   rw [m.g0,n.g0]; exact he _ (by simp [Pencil.stamp])
lemma Moves.fix_stamp (m:P.Moves g x x) : ∀ z∈P.stamp x,g z=z:=
 m.stamp (Moves.refl x)
lemma degree_stamp (T:Finset P.Point)
  (ht : ∀ g:GQ,F.res g=1 → ∃ y∈T,P.Moves g x y):
  (P.stamp x).degree≤F.degree*T.card:=by
 choose b hb using F.surjective_res
 have ex (g:GQ) : ∃ y:T,P.Moves ((b (F.res g))⁻¹*g) x y:=by
  obtain ⟨y,hy,m⟩:=ht ((b (F.res g))⁻¹*g) (by simp [hb])
  exact ⟨⟨y,hy⟩,m⟩
 choose y m using ex
 rw [← F.card_G,show T.card=Nat.card T by simp, ← Nat.card_prod]
 apply Sticker.degree_code _ (fun g ↦ (F.res g,y g))
 intro g h he z hz
 simp only [Prod.mk.injEq] at he
 have n:=m g
 rw [he.1,he.2] at n
 exact (b (F.res h))⁻¹.injective (n.stamp (m h) z hz)
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil} {F:Level}
open Real
lemma multiple (v:FPlace F) (hu:F.Unram v.p) (x:F) (hx:v.abs x≠0)
  (ht:v.abs x<1):
  ∃ j:ℕ,0<j ∧ -log (v.abs x)=j*logPeriod v.p:=by
 have n:=v.isCompletionTower_rat.localRam_eq.trans
  ((Level.unram_iff_ramificationIdx v).mp hu)
 obtain ⟨a,ea⟩:=LocalFld.exists_norm_eq _ _ n (algebraMap F v.Completion x)
 let b:ℚ_[v.p.val]:=a
 change v.abs x = ‖b‖ at ea
 have pos:0 < -log (v.abs x):=neg_pos.mpr
  (log_neg ((v.abs.nonneg _).lt_of_ne hx.symm) ht)
 have eb : -log (v.abs x)=b.valuation*logPeriod v.p:=by
  rw [ea,Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.mp (ea ▸ hx)),log_zpow,
   Int.cast_neg,neg_mul,neg_neg]
  rfl
 have bp:0<b.valuation:=by
  exact_mod_cast (pos_of_mul_pos_left (eb ▸ pos) (logPeriod_pos v.p).le)
 have e:(b.valuation.toNat:ℝ)=b.valuation:=by exact_mod_cast Int.toNat_of_nonneg bp.le
 exact ⟨b.valuation.toNat,by omega,by rw [eb,e]⟩
variable {g:GQ} {x y:P.Point} {v:AbsPlace}
lemma IsFull.contact_multiple (h:P.IsFull) (hx:P.Based x F) (hy:P.Based y F)
  (hv : ¬ v.IsArch) (hn:P.contact v x y≠0)
  {w:FPlace F} (hw:v.res F = .finite w) (hu:F.Unram w.p):
  ∃ j:ℕ,0<j∧P.contact v x y=j*logPeriod w.p:=by
 obtain ⟨i,j,e⟩:=(h.chord_formula hv x y).2
 have mem:P.wedge v x y i j∈F.toIntermediateField:=
  sub_mem (mul_mem (hx.coord ..) (hy.coord ..)) (mul_mem (hx.coord ..) (hy.coord ..))
 have a:=v.abs_res (F:=F) ⟨_,mem⟩
 rw [hw] at a
 have eq:w.abs ⟨_,mem⟩=P.chord v x y:=a.trans e
 rw [← neg_log_chord, ← eq] at hn ⊢
 apply multiple w hu
 · intro f; simp [f] at hn
 · refine lt_of_le_of_ne (eq.le.trans (P.chord_le_one ..)) ?_
   intro f; simp [f] at hn
lemma IsFull.chord_lt (h:P.IsFull) (hv : ¬ v.IsArch)
  (d : ∀ i,v.abs (P.coord v y i-P.coord v x i)<1):
  P.chord v x y<1:=by
 obtain ⟨i,j,e⟩:=(h.chord_formula hv x y).2
 rw [← e,wedge,mul_comm (P.coord v x j)]
 refine lt_of_le_of_lt (NA.mul_sub hv (P.abs_coord v hv ..) (P.abs_coord v hv ..)
  (le_max_left ..) (le_max_right ..)) (max_lt ?_ (d j))
 rw [NA.flip]
 exact d i
private def little (v:AbsPlace) (g:GQ):=
 g•v=v ∧ ∀ z,v.abs z≤1 → v.abs (g z-z)<1
private lemma little_origin (w:FPlace ℚ) (hg:g∈w.inertia):
  ∃ v,v.base = .finite w∧little v g:=by
 obtain ⟨hd,hc⟩:=w.mem_inertia_iff.mp hg
 refine ⟨_,(PlaceOver.origin (.finite w)).property,?_,?_⟩
 · rw [← PlaceOver.val_smul]
   rw [(PlaceOver.smul_origin_eq_iff (v:=.finite w)).mpr hd]
 · simp only [AbsPlace.abs_origin]
   exact hc
private lemma little_transport (h:little v g) (b:GQ):
  little (b⁻¹•v) (b⁻¹*g*b):=by
 refine ⟨by simp [mul_smul,h.1],fun z hz ↦ ?_⟩
 rw [← AbsPlace.abs_smul_apply b,smul_inv_smul] at hz ⊢
 rw [map_sub,show b ((b⁻¹*g*b) z)=g (b z) from b.apply_symm_apply _]
 exact h.2 _ hz
lemma Moves.near_inertia (h:P.IsFull) {p:Nat.Primes} (hg:g∈(ratPlace p).inertia)
  (b:GQ) (m:P.Moves (b⁻¹*g*b) x y):
  ∃ v:AbsPlace,v.base = .finite (ratPlace p)∧P.chord v x y<1:=by
 obtain ⟨u,ub,hu⟩:=little_origin _ hg
 let v:=b⁻¹•u
 have little:=little_transport hu b
 have vb:v.base = .finite (ratPlace p):=by simp [v,ub]
 have hv : ¬ v.IsArch:=by simp [AbsPlace.IsArch,vb]
 have e:(b⁻¹*g*b)•v=v:=little.1
 refine ⟨v,vb,h.chord_lt hv (fun i ↦ ?_)⟩
 have r:=m.coord v i
 rw [e] at r
 rw [r]
 exact little.2 _ (P.abs_coord v hv ..)
private lemma vecLevel {ι:Type} [Fintype ι] (z:ι → Qbar)
  (hz : ∀ i,z i∈F.toIntermediateField):(Pole.vecGrowth z).AtLevel F:=by
 unfold Pole.vecGrowth
 dsimp
 split
 · refine Finset.sup'_induction _ _ (p:=fun p:Pole ↦ p.AtLevel F) (fun _ h _ ↦ Pole.AtLevel.sup h) ?_
   intro i _
   exact Pole.growth_atLevel (F:=F) ⟨_,hz i⟩
 · exact .zero _
lemma Based.depth (hx:P.Based x F) (hy:P.Based y F):
  (P.depth x y).AtLevel F:=by
 rw [Pencil.depth]
 split
 · exact .zero _
 refine Pole.AtLevel.sup ?_ (.zero _)
 refine ((vecLevel _ hx.embeddingVec).add (vecLevel _ hy.embeddingVec)).sub (vecLevel _ ?_)
 intro i
 exact sub_mem (mul_mem (hx.embeddingVec _) (hy.embeddingVec _))
  (mul_mem (hx.embeddingVec _) (hy.embeddingVec _))
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil} {F:Level}
open Real Finset
variable (P)
private def mini (m j:ℕ):Finset P.Point:=
 (Polynomial.nthRootsFinset m (j+1:Qbar)).biUnion
  (fun z ↦ (P.finite_affineFiber z).toFinset)
variable {m : ℕ} (hm : 0 < m)
include hm
private lemma mem_mini (j) (x:P.Point):
  x∈P.mini m j ↔ P.y0 x=1∧P.x0 x^m=(j:Qbar)+1:=by
 simp [mini,Polynomial.mem_nthRootsFinset hm,mem_affineFiber]
 exact and_comm
omit hm in
private lemma mini_card (j) : (P.mini m j).card ≤ m * P.deg := by
 refine (card_biUnion_le_card_mul _ _ P.deg ?_).trans (Nat.mul_le_mul_right _ ?_)
 · intro z _
   exact (Set.ncard_eq_toFinset_card _ _).ge.trans (P.ncard_affineFiber_le _)
 · refine (Multiset.toFinset_card_le _).trans ?_
   exact Polynomial.card_nthRoots ..
private def lot (m k:ℕ):=(range k).biUnion (P.mini m)
private lemma lot_card (k):k≤(P.lot m k).card:=by
 have ex (j):(P.mini m j).Nonempty:=by
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (j+1:Qbar) hm
  obtain ⟨x,hx⟩:=P.affineFiber_nonempty z
  exact ⟨x,(P.mem_mini hm j x).mpr ⟨hx.1,by rw [hx.2,hz]⟩⟩
 choose f hf using ex
 refine (card_range k).ge.trans (card_le_card_of_injOn f
  (fun i hi ↦ mem_biUnion.mpr ⟨_,hi,hf i⟩) ?_)
 have val (i):=((P.mem_mini hm ..).mp (hf i)).2
 intro i _ j _ e
 exact Nat.cast_injective (add_right_cancel ((val i).symm.trans (e ▸ val j)))
variable {P} (f:P.IsFull) (hf:P.AtLevel F)
omit hm
def LowSupply (P:Pencil) (F:Level) (K:ℕ):=
 ∀ m Q : ℕ, 0 < m → K*m ≤ Q →
  ∃ T:Finset P.Point,Q≤T.card∧T.card≤2*Q ∧
   ∀ x∈T,(P.stamp x).degree≤K*m ∧
    P.ht x≤log (2*Q)/m ∧
    ∀ g:GQ,F.res g=1 → P.swing g x∈T
include f hf
lemma IsFull.low_supply : ∃ K,P.LowSupply F K:=by
 let K:=P.deg+F.degree*P.deg
 refine ⟨K,fun m Q hm hQ ↦ ?_⟩
 let T:=P.lot m
 have last:Q≤(T (2*Q)).card:=le_trans (by omega) (P.lot_card hm (2*Q))
 have ex : ∃ k,Q≤(T k).card:=⟨_,last⟩
 let k:=Nat.find ex
 have cap:k≤2*Q:=Nat.find_min' ex last
 refine ⟨T k,Nat.find_spec ex,?_,?_⟩
 · cases e:k with
   | zero => simp [T,lot]
   | succ i =>
      have sub:T (i+1)⊆P.mini m i∪T i:=by
       simp [T,lot,range_add_one]
      refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
      have mini:(P.mini m i).card≤Q:=
       (P.mini_card i).trans (le_trans (by rw [mul_comm]; gcongr; unfold K; omega) hQ)
      have prev:(T i).card<Q:=not_le.mp (Nat.find_min ex (show i<k by omega))
      omega
 intro x hx
 obtain ⟨j,hj,small⟩:=mem_biUnion.mp hx
 obtain ⟨y0,val⟩:=(P.mem_mini hm ..).mp small
 have stay (g) (hg:F.res g=1):P.swing g x∈P.mini m j:=by
  have r:=f.moves hf hg x
  rw [P.mem_mini hm,r.y0,r.x0,y0, ← map_pow,val]
  simp
 refine ⟨?_,?_,?_⟩
 · refine (degree_stamp _ (fun g hg ↦ ⟨_,stay g hg,f.moves hf hg x⟩)).trans
    ((Nat.mul_le_mul_left _ (P.mini_card _)).trans ?_)
   rw [mul_comm m, ← mul_assoc]
   gcongr
   unfold K; omega
 · have deg:(1:ℝ)≤P.deg:=by exact_mod_cast P.deg_pos
   rw [le_div_iff₀ (by positivity),mul_comm]
   have le:P.ht x≤hgt (P.x0 x):=by
    rw [← P.deg_mul_ht]
    exact le_mul_of_one_le_left (P.ht_nonneg' _) deg
   refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans ?_
   rw [← hgt_pow,val, ← Nat.cast_add_one,hgt_natCast]
   exact log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hj).trans_le cap)
 · intro g hg
   exact mem_biUnion.mpr ⟨j,hj,stay g hg⟩
end CurveBSD.BSD.P2.Pencil
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2
open CAT
namespace Raw
variable {H:Rig} (Y:Raw H)
def univRegion:Y.Region where
 set _:=Set.univ
 zero_mem _:=trivial
 sup_mem _ _:=trivial
 inf_mem _ _:=trivial
 shift_mem _ _ _:=trivial
 act_mem _ _ _:=trivial
 ten_mem _ _:=trivial
 blk_mem _ _ _ _ _:=trivial
 proj_mem _ _ _:=trivial
 restr_mem _ _ _:=trivial
instance [Y.Geo]:Y.univRegion.raw.Geo:=
 Y.univRegion.geo (fun _ => isClosed_univ) (fun _ => MixClosed.univ)
end Raw
variable {I:Type} [Nonempty I] {G:I → Rig}
 {A B C:piRig G}
namespace Raw
variable (l:Ultrafilter I) (X : ∀ i,Raw (G i))
abbrev piPull (i:I):=(X i).pull (piEval G i)
abbrev piAmbient:=ul l (piPull X)
instance [∀ i,(X i).Geo]:(piAmbient l X).Geo:=
 @instGeoUlAt _ _ l (piPull X) 0 fun i => inferInstanceAs ((X i).pull (piEval G i)).Geo
instance [∀ i,(X i).Geo] [∀ i,(X i).Conical]:(piAmbient l X).Conical:=
 @instConicalUl _ _ l (piPull X)
  (fun i => inferInstanceAs ((X i).pull (piEval G i)).Geo)
  (fun i => inferInstanceAs ((X i).pull (piEval G i)).Conical)
instance [∀ i,(X i).Factor]:(piAmbient l X).Factor:=
 @instFactorUlAt _ _ l (piPull X) 0 fun i => instFactorPull (X i) (piEval G i)
def piMk (x : ∀ i,(X i).pt (A i)):(piAmbient l X).pt A:=
 mkUL l (piPull X) x
variable {l X} {p:(piAmbient l X).Region}
def Sits (a:p.raw.pt A) (x : ∀ i,(X i).pt (A i)):Prop:=Seat a.1 x
def piRow (a:p.raw.pt A) : ∀ i,(X i).pt (A i):=row a.1
lemma sits (a:p.raw.pt A):Sits a (piRow a):=seat a.1
variable {x x' : ∀ i,(X i).pt (A i)}
lemma seat_piMk (hx:UL.Bd l 0 x):Seat (piMk l X x) x:=seat_mk hx
lemma sits_mk (hx:UL.Bd l 0 x) (hm:piMk l X x∈p.set A):
  Sits (p:=p) ⟨_,hm⟩ x:=seat_piMk hx
open Classical in
def pack (p:(piAmbient l X).Region) (x : ∀ i,(X i).pt (A i)):p.raw.pt A:=
 if hm:piMk l X x∈p.set A then ⟨_,hm⟩ else 0
lemma sits_pack (hx:UL.Bd l 0 x) (hm:piMk l X x∈p.set A):
  Sits (pack p x) x:=by
 erw [pack,dite_eq_left hm]
 exact sits_mk hx hm
lemma sits_zero:Sits (0:p.raw.pt A) (fun _ => 0):=seat_zero
namespace Sits
variable {a a':p.raw.pt A} {b:p.raw.pt B} {c:p.raw.pt C}
 {y : ∀ i,(X i).pt (B i)} {z : ∀ i,(X i).pt (C i)}
 (h:Sits a x)
include h
lemma seat:Seat a.1 x:=h
lemma bd:UL.Bd l 0 x:=h.seat.bd
lemma mk_eq:piMk l X x=a.1:=h.seat.mk_eq
lemma mem:piMk l X x∈p.set A:=h.mk_eq.symm ▸ a.2
lemma pack_eq:pack p x=a:=
 Subtype.ext ((sits_pack h.bd h.mem).seat.unique h)
lemma unique (k:Sits a' x):a=a':=Subtype.ext (h.seat.unique k)
lemma congr (e : ∀ᶠ i in (l:Filter I),x i=x' i):Sits a x':=
 h.seat.congr e
lemma eq (k:Sits a' x') (e : ∀ᶠ i in (l:Filter I),x i=x' i):a=a':=
 (h.congr e).unique k
lemma iff:
  Sits a x' ↔ Tendsto (fun i => dist (x' i) (x i)) l (𝓝 0):=
 UL.rep_iff h.seat.rep
lemma act (e:A ≅ B):
  Sits ((Device.act _ e a)) (fun i => (Device.act _ ((piEval G i).mapIso e) (x i))):=
 h.seat.act e
lemma blk (k:Sits b y) (s:SumFrame A B C):
  Sits (Raw.blk _ s a b) (fun i => (Raw.blk _ ((s.image (piEval G i))) (x i) (y i))):=
 h.seat.blk k s
lemma ten (k:Sits b y):
  Sits ((Device.ten _ a b)) (fun i => (Device.ten _ (x i) (y i))):=
 (h.seat.ten k).congr (.of_forall fun i => (X i).act_refl ((Device.ten _ (x i) (y i))))
lemma sup (k:Sits a' x'):Sits (a⊔a') (fun i => x i⊔x' i):=h.seat.sup k
lemma inf (k:Sits a' x'):Sits (a⊓a') (fun i => x i⊓x' i):=h.seat.inf k
lemma shift (t):Sits (shift t a) (fun i => shift t (x i)):=h.seat.shift t
lemma dist_lim (k:Sits a' x'):
  Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')):=
 h.seat.dist_lim k
lemma vol_lim:
  Tendsto (fun i => vol (x i)) l (𝓝 (vol a)):=h.seat.vol_lim
lemma gap_lim (k:Sits a' x'):
  Tendsto (fun i => gap (x i) (x' i)) l (𝓝 (gap a a')):=h.seat.gap_lim k
lemma pair_lim (k:Sits a' x'):
  Tendsto (fun i => pair (x i) (x' i)) l (𝓝 (pair a a')):=h.seat.pair_lim k
lemma cross_lim {b':p.raw.pt B} {y'}
  (h':Sits a' x') (k:Sits b y) (k':Sits b' y'):
  Tendsto (fun i => cross (x i) (x' i) (y i) (y' i)) l (𝓝 (cross a a' b b')):=
 (((((h.ten k).dist_lim (h'.ten k')).pow 2).sub ((h.dist_lim h').pow 2)).sub
  ((k.dist_lim k').pow 2)).div_const 2
lemma centered (hc : ∀ᶠ i in (l:Filter I),Centered (x i)):
  Centered a:=
 tendsto_nhds_unique_of_eventuallyEq (sits_zero.cross_lim h sits_zero h) tendsto_const_nhds hc
variable [∀ i,(X i).Geo] [p.raw.Geo]
lemma mix_lim (k:Sits a' x') {r:I → ℝ} {t} (e:Tendsto r l (𝓝 t)):
  Sits (mix t a a') (fun i => mix (r i) (x i) (x' i)):=by
 rw [Sits,Region.val_mix]
 exact h.seat.mix_lim k e
lemma mix (k:Sits a' x') (t):
  Sits (mix t a a') (fun i => mix t (x i) (x' i)):=
 h.mix_lim k tendsto_const_nhds
lemma mid (k:Sits a' x'):
  Sits (mid a a') (fun i => mid (x i) (x' i)):=h.mix k _
variable [∀ i,(X i).Conical] [p.raw.Conical]
lemma scale_lim {r:I → ℝ} {t} (e:Tendsto r l (𝓝 t)):
  Sits (scale t a) (fun i => scale (r i) (x i)):=by
 rw [Sits,Region.val_scale]
 exact h.seat.scale_lim e
lemma scale (t):Sits (scale t a) (fun i => scale t (x i)):=
 h.scale_lim tendsto_const_nhds
lemma plus (k:Sits a' x'):Sits (plus a a') (fun i => plus (x i) (x' i)):=
 (h.mid k).scale _
end Sits
lemma obeys_piAmbient {L:Law} (h : ∀ᶠ i in (l:Filter I),(X i).Obeys L):
  (piAmbient l X).Obeys L:=
 obeys_ul (h.mono fun i => ((X i).pullEmb (piEval G i)).obeys)
end Raw
variable {P:Places}
open Raw
namespace HeightSystem.ul
variable (l:Ultrafilter I) (S : ∀ i,HeightSystem P (G i))
abbrev gen:=(piAmbient l (fun i => (S i).gen)).tightPart
abbrev loc (v):=(piAmbient l (fun i => (S i).loc v)).univRegion.raw
def R (v) (a:(gen l S).pt A):(loc l S v).pt A:=
 ⟨piMk l _ (fun i => (S i).R v (piRow a i)),trivial⟩
variable {l S} {a:(gen l S).pt A} {x}
lemma R_sits (h:Sits a x) (v):
  Sits (R l S v a) (fun i => (S i).R v (x i)):=by
 have hr:=sits a
 have hb:=hr.bd
 have hb':UL.Bd l 0 (fun i => (S i).R v (piRow a i)):=hb.imp fun _ hb =>
  hb.mono fun i hi => by
   change dist ((S i).R v _) 0≤_
   rw [dist_comm,norm_R,dist_comm]
   exact hi
 refine ((sits_mk hb' _:Sits (R l S v a) _).iff).2 ?_
 exact squeeze_zero (fun _ => dist_nonneg) (fun i => (S i).dist_R ..) (hr.iff.mp h)
end HeightSystem.ul
open HeightSystem.ul in
abbrev HeightSystem.ul (l:Ultrafilter I) (S : ∀ i,HeightSystem P (G i)):
  HeightSystem P (piRig G) where
 gen:=HeightSystem.ul.gen l S
 loc:=HeightSystem.ul.loc l S
 R v _:=HeightSystem.ul.R l S v
 dist_R v _ a b:=le_of_tendsto_of_tendsto'
  ((R_sits (sits a) v).dist_lim (R_sits (sits b) v)) ((sits a).dist_lim (sits b))
  (fun i => (S i).dist_R ..)
 norm_R v _ a:=tendsto_nhds_unique_of_eventuallyEq
  (sits_zero.dist_lim (R_sits (sits a) v)) (sits_zero.dist_lim (sits a))
  (.of_forall fun i => (S i).norm_R ..)
 R_shift v _ t a:=(R_sits ((sits a).shift t) v).eq ((R_sits (sits a) v).shift t)
  (.of_forall fun i => (S i).R_shift ..)
 R_act v _ _ e a:=(R_sits ((sits a).act e) v).eq ((R_sits (sits a) v).act e)
  (.of_forall fun i => (S i).R_act ..)
 R_ten v _ _ a b:=(R_sits ((sits a).ten (sits b)) v).eq
  ((R_sits (sits a) v).ten (R_sits (sits b) v)) (.of_forall fun i => (S i).R_ten ..)
 R_blk v _ _ _ s a b:=(R_sits ((sits a).blk (sits b) s) v).eq
  ((R_sits (sits a) v).blk (R_sits (sits b) v) s) (.of_forall fun i => (S i).R_blk ..)
variable {l:Ultrafilter I} {S : ∀ i,HeightSystem P (G i)}
lemma Raw.Sits.R {a:(HeightSystem.ul l S).gen.pt A} {x}
  (h:Sits a x) (v):
  Sits ((HeightSystem.ul l S).R v a) (fun i => (S i).R v (x i)):=
 HeightSystem.ul.R_sits h v
lemma HeightSystem.obeys_ul {L:Law} (h : ∀ᶠ i in (l:Filter I),(S i).gen.Obeys L):
  (HeightSystem.ul l S).gen.Obeys L:=
 (tightRegion _).emb.obeys (obeys_piAmbient h)
end BSD.H2
end CurveBSD
end
end
