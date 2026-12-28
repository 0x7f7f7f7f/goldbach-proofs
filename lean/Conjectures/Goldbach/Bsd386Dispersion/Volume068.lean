import Conjectures.Goldbach.Bsd386Dispersion.Volume055
import Conjectures.Goldbach.Bsd386Dispersion.Volume056
import Conjectures.Goldbach.Bsd386Dispersion.Volume063
import Conjectures.Goldbach.Bsd386Dispersion.Volume064
import Conjectures.Goldbach.Bsd386Dispersion.Volume065
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.GroupTheory.QuotientGroup.Defs
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.P1.Interpolation
open Set Real
universe u
variable {a B:ℝ} {m:ℝ → ℕ} {E:Set ℝ} {J:Type u}
structure Kept (B:ℝ) (E:Set ℝ) (P:J → ℝ → ℝ):Prop where
 decay:HasDecay B P
 nonneg:0≤P
 zero (j) (x):x∉E → P j x=0
lemma Kept.series {ι:Type*} {p:ι → J → ℝ → ℝ}
  (h : ∀ i,Kept B E (p i)) (hs:DecaySeries B p):
  Kept B E (∑' i,p i):=by
 refine ⟨hs.decay,fun j x => ?_,fun j x hx => ?_⟩
 · rw [hs.eval]
   exact tsum_nonneg (fun i => (h i).nonneg j x)
 · rw [hs.eval,show (fun i => p i j x)=(fun _ => 0) from
    funext fun i => (h i).zero j x hx,tsum_zero]
structure Step (a B:ℝ) (E:Set ℝ) (m:ℝ → ℕ) (k:ℕ) (R D:ℕ → ℝ)
  (f P g:J → ℝ → ℝ):Prop where
 kept:Kept B E P
 decay:HasDecay a g
 nonneg:0≤g
 keep (j:ℕ):decayNorm B j P≤R j*decayNorm a (j+k) f
 discard (j:ℕ):decayNorm a j g≤D j*decayNorm a (j-1) f
 jets:JetMatch m (P+g) f
 label {i j}:f i=f j → P i=P j∧g i=g j
namespace Step
variable {p:J → ℝ → ℝ} {b:ℝ}
private def mask (L:ℝ):=trPlateau (-(L/2)) (-(L/4)) (L/4) (L/2)
private def cut (p:J → ℝ → ℝ) (L:ℝ) (j:J) (x:ℝ):=mask L x*p j x
private lemma mask_decay (L:ℝ):HasDecay 0 (fun _:J => mask L):=(decay_trPlateau ..).1
private lemma cut_decay (hp:HasDecay b p) (L:ℝ):HasDecay b (cut p L):=by
 simpa only [zero_add] using! (mask_decay L).smul hp
private lemma cut_bound (hp:HasDecay b p) {L:ℝ} (hL:4≤L) (j:ℕ):
  decayNorm b j (cut p L)≤2^j*plateauCost j 1 1*decayNorm b j p:=by
 have:=(mask_decay L).norm_smul hp j
 rw [zero_add] at this
 refine this.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left ?_ (by positivity)) (decayNorm_nonneg ..))
 refine ((decay_trPlateau ..).2 j).trans_eq ?_
 have h : |(L/4)⁻¹| ≤ 1:=by
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ ((show 1≤L/4 by linarith).trans (le_abs_self _))
 rw [show -(L/4) - -(L/2)=L/4 by ring,show L/2-L/4=L/4 by ring]
 simp only [plateauCost,stepCost,max_eq_left h,abs_one,max_self]
private def left (p:J → ℝ → ℝ) (u L:ℝ):=
 shift u (cut p L)
private def right (p:J → ℝ → ℝ) (u L:ℝ):=
 shift u (p-cut p L)
private lemma split (p:J → ℝ → ℝ) (u L:ℝ):
  shift u p=left p u L+right p u L:=by
 ext
 simp [left,right,shift]
private lemma left_kept (hb:B≤b) (hp:HasDecay b p) (h:0≤p)
  {u L:ℝ} (hr:Icc (u-L/2) (u+L/2)⊆E):
  Kept B E (left p u L):=by
 refine ⟨(cut_decay (hp.mono hb) _).shift u,
  fun j x => mul_nonneg (trPlateau.nonneg ..) (h j (x-u)),fun j x hx => ?_⟩
 have he:mask L (x-u)=0:=by
  by_contra ne
  obtain ⟨h₁,h₂⟩:=trPlateau.support_subset ne
  exact hx (hr ⟨by linarith,by linarith⟩)
 simp [left,shift,cut,he]
private lemma right_decay (ha:a≤b) (hp:HasDecay b p) (u L:ℝ):
  HasDecay a (right p u L):=
 ((hp.sub (cut_decay hp _)).mono ha).shift u
private lemma right_nonneg (h:0≤p) (u L:ℝ):0≤right p u L:=
 fun j x => sub_nonneg.mpr (mul_le_of_le_one_left (h j (x-u)) (trPlateau.le_one ..))
private lemma left_bound (hB:0<B) (hb:B≤b) (hp:HasDecay b p) (u:ℝ) {L:ℝ}
  (hL:4≤L) (j:ℕ):
  decayNorm B j (left p u L) ≤
   exp (B*|u|)*(cutCost j*decayNorm b j p):=by
 refine (((cut_decay hp L).mono hb).norm_shift u j).trans ?_
 rw [abs_of_pos hB]
 refine mul_le_mul_of_nonneg_left (((cut_decay hp _).norm_mono hb j).trans ?_) (exp_pos _).le
 exact (cut_bound hp hL j).trans (mul_le_mul_of_nonneg_right
  (le_add_of_nonneg_left zero_le_one) (decayNorm_nonneg ..))
private lemma right_bound (ha:0<a) (hab:a≤b) (hp:HasDecay b p) (u:ℝ) {L:ℝ}
  (hL:4≤L) (j:ℕ):
  decayNorm a j (right p u L) ≤
   exp (a*|u| + (a-b)*(L/4))*(cutCost j*decayNorm b j p):=by
 refine (((hp.sub (cut_decay hp L)).mono hab).norm_shift u j).trans ?_
 rw [abs_of_pos ha,exp_add,mul_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
 refine ((hp.sub (cut_decay hp _)).norm_weight (exp_nonneg ((a-b)*(L/4))) ?_ j).trans ?_
 · intro i x hx
   apply exp_le_exp.mpr
   refine mul_le_mul_of_nonpos_left ?_ (sub_nonpos.mpr hab)
   by_contra! he
   have:mask L x=1:=trPlateau.one (by linarith) (by linarith) (abs_le.mp he.le)
   exact hx (by simp [cut,this])
 · refine mul_le_mul_of_nonneg_left ((hp.norm_sub (cut_decay hp _) j).trans ?_) (exp_nonneg _)
   rw [cutCost,add_mul,one_mul]
   exact add_le_add le_rfl (cut_bound hp hL j)
private def length (M:ℕ) (A:ℝ) (n:ℤ):=A+(M+5:ℝ)*log (W n)
variable {C A:ℝ} {M:ℕ} {n:ℤ}
private lemma length_ok (M:ℕ) (hA:1≤A) (n:ℤ):4≤length M A n:=by
 have hl:(3:ℝ)/5≤log (W n):=by
  have hp:(0:ℝ)<5/4:=by norm_num
  refine le_trans ?_ (Real.log_le_log (pow_pos hp 3) ?_)
  · rw [Real.log_pow]
    linarith [one_sub_inv_le_log_of_pos hp]
  · unfold W; linarith [abs_nonneg (n:ℝ)]
 unfold length
 linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (log_W_pos n).le]
private structure Choice (a B C b:ℝ) (M k:ℕ):Prop where
 ha:0<a
 hB:a≤B
 hb:B≤b
 tail:2*a*C+(a-b)/4 ≤ -1
 loss:M+2+(a+B)*C*(M+5)≤(k:ℝ)
variable {k:ℕ}
private lemma Choice.left (c:Choice a B C b M k) {u:ℝ} (hu : |u| ≤ C*length M A n)
  (j:ℕ) (h:ℝ):
  B*|u| + (h+a*|u| + ((M:ℝ)+j-((j+k:ℕ):ℝ))*log (W n)) ≤
   (h+(a+B)*C*A)-2*log (W n):=by
 push_cast
 unfold length at hu
 linarith only [mul_le_mul_of_nonneg_left hu
  (add_nonneg c.ha.le (c.ha.le.trans c.hB)),
  mul_le_mul_of_nonneg_right c.loss (log_W_pos n).le]
private lemma Choice.right (c:Choice a B C b M k) (hA:1≤A)
  {u:ℝ} (hu : |u| ≤ C*length M A n) (j:ℕ) (h:ℝ):
  (a*|u| + (a-b)*(length M A n/4)) +
    (h+a*|u| + ((M:ℝ)+j-((j-1:ℕ):ℝ))*log (W n)) ≤
   (h-A)-2*log (W n):=by
 have hj:(j:ℝ)≤((j-1:ℕ):ℝ)+1:=by exact_mod_cast (show j≤(j-1)+1 by omega)
 have ht:=mul_le_mul_of_nonneg_right c.tail
  ((show (0:ℝ)≤4 by norm_num).trans (length_ok M hA n))
 unfold length at hu ht ⊢
 linarith only [ht,mul_le_mul_of_nonneg_left hu c.ha.le,
  mul_le_mul_of_nonneg_right hj (log_W_pos n).le,log_W_pos n]
private def sumCost (l:ℕ → ℕ) (K:ℕ → ℕ → ℝ) (j:ℕ):ℝ:=
 (∑' n:ℤ,1/W n^2)*(cutCost j*K j (l j))
variable {K:ℕ → ℕ → ℝ}
private lemma sumCost_pos (hK : ∀ i j,0<K i j) (l:ℕ → ℕ) (j:ℕ):
  0<sumCost l K j:=
 mul_pos (summable_W.tsum_pos (fun _ => by positivity) 0 (by positivity))
  (mul_pos (cutCost_pos _) (hK ..))
private lemma pay {n:ℤ} {K c N r s t:ℝ} (hc:0≤c) (hK:0≤K) (hN:0≤N)
  (h:r+s≤t-2*log (W n)):
  exp r*(c*(K * exp s*N)) ≤
   (1/W n^2)*((c*K)*exp t*N):=by
 calc
  _=c*K * exp (r+s)*N:=by rw [exp_add]; ring
  _≤c*K * exp (t-2*log (W n))*N:=by gcongr
  _=_:=by rw [exp_sub,two_mul,exp_add,exp_log (W_pos _)]; generalize W (n:ℝ)=w; ring
variable {f:J → ℝ → ℝ} {u:ℤ → ℝ} {h:ℝ}
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
 {q P:ℤ → J → ℝ → F}
private def Bound (a b:ℝ) (M:ℕ) (K:ℕ → ℕ → ℝ) (h:ℝ)
  (f:J → ℝ → ℝ) (u:ℤ → ℝ) (q:ℤ → J → ℝ → F):Prop:=
 ∀ (n:ℤ) (k l:ℕ),decayNorm b k (q n) ≤
   K k l*exp (h+a*|u n| + ((M:ℝ)+k-l)*log (W n))*decayNorm a l f
private lemma series (l:ℕ → ℕ) (t:ℝ) {r:ℤ → ℝ}
  (hp:Bound a b M K h f u q) (hK : ∀ i j,0<K i j)
  (hB:0≤B) (hP : ∀ n,HasDecay B (P n))
  (hc : ∀ n j,decayNorm B j (P n)≤exp (r n)*(cutCost j*decayNorm b j (q n)))
  (ht : ∀ (n:ℤ) (j:ℕ),
   r n+(h+a*|u n| + ((M:ℝ)+j-(l j:ℝ))*log (W n))≤t-2*log (W n)):
  DecaySeries B P ∧
  ∀ j, decayNorm B j (∑' n, P n) ≤ sumCost l K j * exp t * decayNorm a (l j) f := by
 have hbound (j:ℕ) (n:ℤ):
   decayNorm B j (P n) ≤
    (1/W n^2)*((cutCost j*K j (l j))*exp t*decayNorm a (l j) f):=
  (hc n j).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (hp n j (l j)) (cutCost_pos j).le) (exp_pos _).le).trans
   (pay (cutCost_pos j).le (hK ..).le (decayNorm_nonneg ..) (ht n j)))
 have hs:DecaySeries B P:=⟨hB,hP,fun j =>
  (summable_W.mul_right _).of_nonneg_of_le (fun _ => decayNorm_nonneg ..) (hbound j)⟩
 refine ⟨hs,fun j => (hs.norm j).trans (((hs.summable_norm j).tsum_le_tsum
  (hbound j) (summable_W.mul_right _)).trans_eq ?_)⟩
 rw [tsum_mul_right]
 unfold sumCost
 simp only [mul_assoc]
private lemma full (choice:Choice a B C b M k) (hK : ∀ i j,0<K i j)
  (hu : ∀ n, |u n| ≤ C*length M A n)
  (hp:Bound a b M K h f u q) (hq : ∀ n,HasDecay b (q n)):
  DecaySeries B (fun n => shift (u n) (q n)):=by
 have hB:=choice.ha.trans_le choice.hB
 refine (series (· + k) _ hp hK hB.le (fun n => ((hq n).mono choice.hb).shift (u n))
  ?_ (fun n j => choice.left (hu n) j h)).1
 intro n j
 refine (((hq n).mono choice.hb).norm_shift (u n) j).trans ?_
 rw [abs_of_pos hB]
 refine mul_le_mul_of_nonneg_left (((hq n).norm_mono choice.hb j).trans ?_) (exp_pos _).le
 exact le_mul_of_one_le_left (decayNorm_nonneg ..) (le_add_of_nonneg_right
  (mul_nonneg (by positivity) (plateauCost_nonneg ..)))
private lemma make (choice:Choice a B C b M k) (hK : ∀ i j,0<K i j)
  (hA:1≤A) (he:Room E 0 C)
  (hpack : ∀ u, ∃ (v:_ → _) (p:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f →
    GoodPackets a b M K h m f u (v f) (p f)):
  ∃ (P g:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f → Step a B E m k
   (fun j => sumCost (· + k) K j*exp (h+(a+B)*C*A))
   (fun j => sumCost (· - 1) K j*exp (h-A)) f (P f) (g f):=by
 have hB:=choice.ha.trans_le choice.hB
 have hab:=choice.hB.trans choice.hb
 let L:=length M A
 have hL (n):4≤L n:=length_ok M hA n
 choose u hu hu' using fun n => he (L n) (le_trans (by norm_num) (hL n))
 simp only [sub_zero] at hu
 obtain ⟨v,p,hvp⟩:=hpack u
 let X f n:=left (p f n) (u n) (L n)
 let Y f n:=right (p f n) (u n) (L n)
 refine ⟨fun f => ∑' n,X f n,fun f => ∑' n,Y f n,fun f hf => ?_⟩
 have hp:=hvp f hf
 have bv:Bound a b M K h f u (v f):=fun n j l => (max_le_iff.mp (hp.bound n j l)).1
 have bp:Bound a b M K h f u (p f):=fun n j l => (max_le_iff.mp (hp.bound n j l)).2
 have hjet:=hp.jets hB (full choice hK hu bv hp.decayV) (full choice hK hu bp hp.decay)
 have hx (n):Kept B E (X f n):=
  left_kept choice.hb (hp.decay n) (hp.nonneg n) (hu' n)
 have hy (n):HasDecay a (Y f n):=right_decay hab (hp.decay n) _ _
 obtain ⟨hsx,hcx⟩:=series (· + k) _ bp hK hB.le (fun n => (hx n).decay)
  (fun n j => left_bound hB choice.hb (hp.decay n) (u n) (hL n) j)
  (fun n j => choice.left (hu n) j h)
 obtain ⟨hsy,hcy⟩:=series (· - 1) _ bp hK choice.ha.le hy
  (fun n j => right_bound choice.ha hab (hp.decay n) (u n) (hL n) j)
  (fun n j => choice.right hA (hu n) j h)
 refine ⟨Kept.series hx hsx,hsy.decay, ?_,hcx,hcy, ?_, ?_⟩
 · intro j t
   simp only [hsy.eval]
   exact tsum_nonneg fun n => right_nonneg (hp.nonneg n) (u n) (L n) j t
 · have heq (n):shift (u n) (p f n)=X f n+Y f n:=split _ _ _
   simpa only [heq,hsx.summable.tsum_add hsy.summable] using hjet
 · intro i j hij
   constructor
   · funext t
     simp only [hsx.eval]
     unfold X left shift cut
     simp only [hp.label hij]
   · funext t
     simp only [hsy.eval]
     unfold Y right shift
     simp only [Pi.sub_apply,cut,hp.label hij]
lemma one_step {D:ℝ} (ha:0<a) (hB:a≤B) (hC:0<C) (hD:0<D):
  ∃ (k:ℕ) (H:ℝ) (R S:ℕ → ℝ),0<H∧(∀ j,0<R j)∧(∀ j,0<S j) ∧
   ∀ {m:ℝ → ℕ} {δ:ℝ},(∀ y,m (-y)=m y) → LogSparse m D → ZeroGap m δ →
   ∀ {A:ℝ},1≤A → ∀ {E:Set ℝ},Room E 0 C →
   ∀ (J:Type u), ∃ (P g:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f →
    Step a B E m k
     (fun j => R j*exp (H/δ+(a+B)*C*A))
     (fun j => S j*exp (H/δ-A)) f (P f) (g f):=by
 let b:=B+4+8*a*C
 have hb:B≤b:=by unfold b; nlinarith
 obtain ⟨M,K,H,hK,hH,h⟩:=exists_packets.{u} ha (hB.trans hb) hD
 let k := ⌈M+2+(a+B)*C*(M+5)⌉₊
 have hc:Choice a B C b M k:=⟨ha,hB,hb,by unfold b; linarith,Nat.le_ceil _⟩
 exact ⟨k,H,_,_,hH,sumCost_pos hK (· + k),sumCost_pos hK (· - 1),
  fun hs hm hg _ hA _ he _ => make hc hK hA he (h hs hm hg)⟩
lemma contracting {D:ℝ} (ha:0<a) (hB:a≤B) (hC:0<C) (hD:0<D):
  ∃ (k:ℕ) (T:ℝ) (R S:ℕ → ℝ),
   0<T∧(∀ j,0<R j)∧(∀ j,0<S j)∧S 0≤1/2 ∧
   ∀ {m:ℝ → ℕ} {δ:ℝ},(∀ y,m (-y)=m y) → LogSparse m D → ZeroGap m δ →
   ∀ {E:Set ℝ},Room E 0 C →
   ∀ (J:Type u), ∃ (P g:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f →
    Step a B E m k (fun j => R j*exp (T/δ)) S f (P f) (g f):=by
 obtain ⟨k,H,R,S,hH,hR,hS,h⟩:=one_step.{u} ha hB hC hD
 let A:=1+2*S 0
 have hA:1≤A:=le_add_of_nonneg_right (mul_nonneg (by norm_num) (hS _).le)
 have hB':=ha.trans_le hB
 refine ⟨k,(1+(a+B)*C)*H,(fun j => R j*exp ((a+B)*C*A)),(fun j => S j*exp (-A)),
  by positivity,fun j => mul_pos (hR j) (exp_pos _),fun j => mul_pos (hS j) (exp_pos _),
  ?_, ?_⟩
 · dsimp only
   rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
   have:=add_one_le_exp A
   unfold A at *
   linarith
 intro m δ hs hm hg E he J
 have hA':1≤A+H/δ:=hA.trans (le_add_of_nonneg_right (div_pos hH hg.pos).le)
 have hr (j):R j*exp (H/δ+(a+B)*C*(A+H/δ)) =
   R j*exp ((a+B)*C*A)*exp ((1+(a+B)*C)*H/δ):=by
  rw [mul_assoc (R j), ← exp_add]
  congr 2
  ring
 simpa only [hr,show H/δ-(A+H/δ) = -A by ring] using h hs hm hg hA' he J
end Step
end CurveBSD.BSD.P1.Interpolation
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.P1
open CurveBSD
open Filter
open scoped Topology
section
variable {ι:Type*} {E:ι → Type*} [∀ i,NormedAddCommGroup (E i)]
lemma l2_iff {x : ∀ i,E i}:Memℓp x 2 ↔ Summable (fun i ↦ ‖x i‖ ^ 2):=by
 rw [memℓp_gen_iff (by norm_num)]
 simp
lemma l2_hasSum (x:lp E 2):HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2):=by
 simpa using lp.hasSum_norm (by norm_num) x
lemma l2_tendsto {α:Type*} {l:Filter α} {X:α → lp E 2} {x:lp E 2} {b:ι → ℝ}
  (hb:Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2≤b i)
  (ht : ∀ i,Tendsto (fun t ↦ X t i) l (𝓝 (x i))):
  Tendsto X l (𝓝 x):=by
 rw [tendsto_iff_norm_sub_tendsto_zero]
 suffices Tendsto (fun t ↦ ‖X t-x‖ ^ 2) l (𝓝 0) by simpa using this.sqrt
 simp_rw [← (l2_hasSum _).tsum_eq]
 rw [← tsum_zero (α:=ℝ) (β:=ι)]
 refine tendsto_tsum_of_dominated_convergence
  ((hb.add (l2_hasSum x).summable).mul_left 2) (fun i ↦ ?_) ?_
 · simpa using ((ht i).sub_const (x i)).norm.pow 2
 · filter_upwards [h] with t ht'
   intro i
   change ‖‖X t i-x i‖ ^ 2‖ ≤ 2*(b i + ‖x i‖ ^ 2)
   rw [Real.norm_of_nonneg (sq_nonneg _)]
   refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
   nlinarith [ht' i,sq_nonneg (‖X t i‖ - ‖x i‖)]
lemma l2_exists_limit {α:Type*} {l:Filter α} [l.NeBot] {X:α → lp E 2}
  {x : ∀ i,E i} {b:ι → ℝ}
  (hb:Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2≤b i)
  (ht : ∀ i,Tendsto (fun t ↦ X t i) l (𝓝 (x i))):
  ∃ y:lp E 2,(∀ i,y i=x i)∧Tendsto X l (𝓝 y):=
 ⟨⟨x,l2_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
   (fun i ↦ le_of_tendsto ((ht i).norm.pow 2) (h.mono fun _ hx ↦ hx i)) hb)⟩,
  fun _ ↦ rfl,l2_tendsto hb h ht⟩
variable (p:ι → Prop) [DecidablePred p]
def l2Cut (x:lp E 2):lp E 2:=
 ⟨fun i ↦ if p i then x i else 0,(lp.memℓp x).mono' (by intro; split <;> simp)⟩
lemma continuous_l2Cut:Continuous (l2Cut (E:=E) p):=by
 refine (LipschitzWith.of_dist_le_mul (K:=1) (fun x y ↦ ?_)).continuous
 rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
 apply lp.norm_mono (by norm_num)
 intro i
 change ‖(if p i then x i else 0)-(if p i then y i else 0)‖ ≤ ‖x i-y i‖
 split <;> simp
end
open Common MeasureTheory
open scoped Matrix.Norms.Frobenius
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
abbrev DivIndex:=Irr Gal(K/ℚ)×ℝ
def DivArray:Type:=lp (fun i:DivIndex K ↦ i.1.Mat) 2
variable {K}
namespace DivIndex
def coeff (i:DivIndex K):ℝ:=signedOrder i.1 (center i.2)
def weight (i:DivIndex K):ℝ := √(|i.coeff| / 2)
lemma weight_sq (i:DivIndex K):i.weight^2 = |i.coeff| / 2:=Real.sq_sqrt (by positivity)
def parity (i:DivIndex K):ℝ:=if i.coeff<0 then -1 else 1
lemma parity_abs (i:DivIndex K):i.parity * |i.coeff| = i.coeff:=by
 unfold parity
 split
 · rw [abs_of_neg (by assumption)]
   ring
 · rw [abs_of_nonneg (le_of_not_gt (by assumption)),one_mul]
end DivIndex
namespace DivArray
variable (K) in
abbrev Model:=lp (fun i:DivIndex K ↦ i.1.Mat) 2
instance:NormedAddCommGroup (DivArray K):=
 inferInstanceAs (NormedAddCommGroup (Model K))
open scoped HilbertSchmidt in
instance:InnerProductSpace ℂ (DivArray K):=
 inferInstanceAs (InnerProductSpace ℂ (Model K))
instance:InnerProductSpace ℝ (DivArray K):=InnerProductSpace.complexToReal
def toLp (X:DivArray K):Model K:=X
def eval (X:DivArray K) (i:DivIndex K):i.1.Mat:=X.toLp i
instance:CoeFun (DivArray K) (fun _ ↦ ∀ i:DivIndex K,i.1.Mat):=
 ⟨eval⟩
section
omit [IsGalois ℚ K]
variable (X Y:DivArray K) (i:DivIndex K)
lemma zero_apply:(0:DivArray K) i=0:=rfl
lemma add_apply:(X+Y) i=X i+Y i:=rfl
lemma sub_apply:(X-Y) i=X i-Y i:=rfl
lemma smul_apply (a:ℝ):(a•X) i=a•X i:=rfl
lemma csmul_apply (a:ℂ):(a•X) i=a•X i:=rfl
lemma norm_apply_le : ‖X i‖ ≤ ‖X‖ := lp.norm_apply_le_norm (by norm_num) X.toLp i
def evalCLM:DivArray K →L[ℂ] i.1.Mat:=
 LinearMap.mkContinuous {
  toFun:=fun X ↦ X i,map_add':=fun _ _ ↦ rfl,map_smul':=fun _ _ ↦ rfl
 } 1 (fun X ↦ (norm_apply_le X i).trans (one_mul _).ge)
lemma sum_apply {α:Type*} (s:Finset α) (f:α → DivArray K):
  (∑ j∈s,f j) i = ∑ j∈s,f j i:=map_sum (evalCLM i) f s
lemma ext {X Y:DivArray K} (h : ∀ i,X i=Y i):X=Y:=
 lp.ext (f:=X.toLp) (g:=Y.toLp) (funext h)
lemma hasSum_norm:HasSum (fun i ↦ ‖X i‖ ^ 2) (‖X‖ ^ 2):=l2_hasSum X.toLp
lemma norm_mono {X Y:DivArray K} (h : ∀ i, ‖X i‖ ≤ ‖Y i‖) : ‖X‖ ≤ ‖Y‖ :=
 lp.norm_mono (x:=X.toLp) (y:=Y.toLp) (by norm_num) h
lemma tendsto {α:Type*} {l:Filter α} {X:α → DivArray K}
  {x:DivArray K} {b:DivIndex K → ℝ}
  (hb:Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2≤b i)
  (ht : ∀ i,Tendsto (fun t ↦ X t i) l (𝓝 (x i))):
  Tendsto X l (𝓝 x):=
 l2_tendsto (X:=fun t ↦ (X t).toLp) (x:=x.toLp) hb h ht
lemma exists_limit {α:Type*} {l:Filter α} [l.NeBot] {X:α → DivArray K}
  {x : ∀ i:DivIndex K,i.1.Mat} {b:DivIndex K → ℝ}
  (hb:Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2≤b i)
  (ht : ∀ i,Tendsto (fun t ↦ X t i) l (𝓝 (x i))):
  ∃ y:DivArray K,(∀ i,y i=x i)∧Tendsto X l (𝓝 y):=
 l2_exists_limit (X:=fun t ↦ (X t).toLp) hb h ht
end
def negProj (X:DivArray K):DivArray K:=
 l2Cut (fun i ↦ i.coeff<0) X.toLp
private lemma continuous_negProj:Continuous (negProj (K:=K)):=
 by exact continuous_l2Cut (fun i:DivIndex K ↦ i.coeff<0) (E:=fun i ↦ i.1.Mat)
def q (X:DivArray K):ℝ:=
 ‖X‖ ^ 2-2 * ‖negProj X‖ ^ 2
lemma continuous_q:Continuous (q (K:=K)):=
 (continuous_norm.pow 2).sub (continuous_const.mul (continuous_negProj.norm.pow 2))
lemma hasSum_q (X:DivArray K):
  HasSum (fun i:DivIndex K ↦ i.parity * ‖X i‖ ^ 2) (q X):=by
 unfold q
 refine ((hasSum_norm X).sub ((hasSum_norm (negProj X)).mul_left 2)).congr_fun
  (fun i ↦ ?_)
 change i.parity*_ = ‖X i‖ ^ 2-2 * ‖if i.coeff<0 then X i else 0‖ ^ 2
 unfold DivIndex.parity
 split
 · ring
 · simp
lemma q_smul (c:ℝ) (X:DivArray K):q (c•X)=c^2*q X:=by
 refine (hasSum_q _).unique (((hasSum_q X).mul_left (c^2)).congr_fun fun i ↦ ?_)
 change i.parity * ‖c•X i‖ ^ 2=_
 rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_left_comm]
omit [IsGalois ℚ K]
def phase (z:ℝ → Circle) (X:DivArray K):DivArray K:=
 ⟨fun i ↦ (z i.2:ℂ)•X i,
  (lp.memℓp X.toLp).mono' (fun i ↦ by rw [norm_smul,Circle.norm_coe,one_mul]; exact le_rfl)⟩
lemma phase_apply (z:ℝ → Circle) (X:DivArray K) (i:DivIndex K):
  phase z X i=(z i.2:ℂ)•X i:=rfl
lemma norm_phase_apply (z:ℝ → Circle) (X:DivArray K) (i:DivIndex K):
  ‖phase z X i‖ = ‖X i‖ := by rw [phase_apply,norm_smul,Circle.norm_coe,one_mul]
lemma phase_sub (z:ℝ → Circle) (X Y:DivArray K):phase z (X-Y)=phase z X-phase z Y:=
 ext (fun i ↦ by rw [phase_apply,sub_apply,smul_sub,sub_apply,phase_apply,phase_apply])
lemma norm_phase (z:ℝ → Circle) (X:DivArray K) : ‖phase z X‖ = ‖X‖ :=
 le_antisymm (norm_mono fun i ↦ (norm_phase_apply z X i).le)
  (norm_mono fun i ↦ (norm_phase_apply z X i).ge)
lemma continuous_phase (X:DivArray K):Continuous (fun z ↦ phase z X):=by
 refine continuous_iff_continuousAt.mpr fun z ↦ tendsto X.hasSum_norm.summable
  (Eventually.of_forall fun w i ↦ by rw [norm_phase_apply]) (fun i ↦ ?_)
 simp only [phase_apply]
 exact ((continuous_subtype_val.comp (continuous_apply _)).tendsto z).smul tendsto_const_nhds
def shiftPhase (t:ℝ) (y:ℝ):Circle:=Circle.exp (y*t)
lemma shiftPhase_coe (t y:ℝ):
  (shiftPhase t y:ℂ)=Complex.exp (Complex.I*y*t):=by
 rw [shiftPhase,Circle.coe_exp,Complex.ofReal_mul,mul_comm _ Complex.I,mul_assoc]
lemma shiftPhase_add (s t:ℝ):shiftPhase (s+t)=shiftPhase s*shiftPhase t:=by
 funext y
 simp [shiftPhase,mul_add]
end DivArray
def DivIndex.decay (d:Irr Gal(K/ℚ) → ℝ) (i:DivIndex K):ℝ:=
 (i.weight*(d i.1/(1 + |i.2|)))^2
lemma DivIndex.decay_summable (d:Irr Gal(K/ℚ) → ℝ):Summable (DivIndex.decay d):=by
 apply (summable_prod_of_nonneg (f:=DivIndex.decay d) (fun i ↦ sq_nonneg _)).mpr
 refine ⟨fun r ↦ ?_,(hasSum_fintype _).summable⟩
 refine (((signedOrder_summable r).comp_injective center_injective).mul_right
  (d r^2/2)).congr (fun y ↦ ?_)
 rw [decay,mul_pow,div_pow,weight_sq,coeff]
 dsimp only [Function.comp_def]
 rw [center_im]
 ring
def packetAt (f:Gal(K/ℚ) → ℝ → ℝ) (i:DivIndex K):i.1.Mat:=
 i.weight•fourier i.1 f (center i.2)
open scoped Classical in
variable (K) in
def packet (f:Gal(K/ℚ) → ℝ → ℝ):DivArray K:=
 if h:Memℓp (packetAt f) 2 then ⟨packetAt f,h⟩ else 0
lemma norm_packetAt_le {f:Gal(K/ℚ) → ℝ → ℝ} (d:Irr Gal(K/ℚ) → ℝ) (i:DivIndex K)
  (h : ‖fourier i.1 f (center i.2)‖ ≤ d i.1/(1 + |i.2|)):
  ‖packetAt f i‖ ^ 2 ≤ i.decay d := by
 have hw : 0 ≤ i.weight := Real.sqrt_nonneg _
 rw [packetAt,norm_smul,Real.norm_of_nonneg hw]
 exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hw) 2
namespace BVSignal
section
variable {J:Type*} {f h:J → ℝ → ℝ}
lemma of_bvTest (hf:BVTest f):BVSignal f:=⟨hf.integrable,hf.bv⟩
lemma add (hf:BVSignal f) (hh:BVSignal h):BVSignal (f+h):=
 ⟨fun g ↦ (hf.integrable g).add (hh.integrable g),fun g ↦ (hf.bv g).add (hh.bv g)⟩
lemma smul (hf:BVSignal f) (c:ℝ):BVSignal (c•f):=
 ⟨fun g ↦ (hf.integrable g).smul c,fun g ↦ (hf.bv g).const_smul c⟩
lemma shift (hf:BVSignal f) (t:ℝ):BVSignal (fun g x ↦ f g (x-t)):=
 ⟨fun g ↦ (hf.integrable g).comp_add_right (-t),
  fun g ↦ (hf.bv g).comp_mono (fun _ _ h ↦ sub_le_sub_right h t)⟩
end
variable {f h:Gal(K/ℚ) → ℝ → ℝ}
lemma packet_l2 (hf:BVSignal f):Memℓp (packetAt f) 2:=by
 choose A hA using fun g ↦ (hf.bv g).exists_variationBound
 obtain ⟨C,hC⟩:=(Set.finite_range A).bddAbove
 let:=Fintype.ofFinite Gal(K/ℚ)
 let d:=fun r:Irr Gal(K/ℚ) ↦ √r.d *
  ((Nat.card Gal(K/ℚ):ℝ)⁻¹*(∑ g, ∫ x, ‖f g x‖)+C)
 exact l2_iff.mpr (Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _)
  (fun i ↦ norm_packetAt_le d i (norm_fourier_center_le_div _ hf.integrable
   (fun g ↦ (hA g).mono (hC (Set.mem_range_self g))) _)) (DivIndex.decay_summable d))
lemma packet_apply (hf:BVSignal f) (i:DivIndex K):
  packet K f i=i.weight•fourier i.1 f (center i.2):=by
 erw [packet,dite_eq_left hf.packet_l2]
 rfl
lemma packet_add (hf:BVSignal f) (hh:BVSignal h):
  packet K (f+h)=packet K f+packet K h:=
 DivArray.ext fun i ↦ by
  rw [DivArray.add_apply,hf.packet_apply,hh.packet_apply,
   (hf.add hh).packet_apply,fourier_add_center _ hf.integrable hh.integrable,smul_add]
lemma packet_smul (hf:BVSignal f) (c:ℝ):
  packet K (c•f)=c•packet K f:=
 DivArray.ext fun i ↦ by
  rw [DivArray.smul_apply,hf.packet_apply,(hf.smul c).packet_apply,
   fourier_smul,smul_comm]
open DivArray in
lemma packet_shift (hf:BVSignal f) (t:ℝ):
  packet K (fun g x ↦ f g (x-t))=phase (shiftPhase t) (packet K f):=
 DivArray.ext fun i ↦ by
  rw [phase_apply,hf.packet_apply,(hf.shift t).packet_apply,
   shiftPhase_coe,fourier_shift,smul_comm]
  rw [center,add_sub_cancel_left]
lemma packet_hasSum_norm (hf:BVSignal f):
  HasSum (fun i:DivIndex K ↦ |i.coeff| * ‖fourier i.1 f (center i.2)‖ ^ 2/2)
   (‖packet K f‖ ^ 2):=
 (DivArray.hasSum_norm _).congr_fun fun i ↦ by
  rw [hf.packet_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,i.weight_sq]
  ring
lemma packet_hasSum_q (hf:BVSignal f):
  HasSum (fun i:DivIndex K ↦ i.coeff * ‖fourier i.1 f (center i.2)‖ ^ 2/2)
   (packet K f).q:=
 (DivArray.hasSum_q _).congr_fun fun i ↦ by
  rw [hf.packet_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,i.weight_sq,
   ← mul_assoc i.parity, ← mul_div_assoc,i.parity_abs]
  ring
lemma packet_q_of_location (hf:BVSignal f)
  (hloc : ∀ (r:Irr Gal(K/ℚ)) (s:ℂ),signedOrder r s≠0 → s.re=1/2):
  (packet K f).q=weil K f:=by
 rw [weil_of_location K f hloc, ← hf.packet_hasSum_q.tsum_eq,
  hf.packet_hasSum_q.summable.tsum_prod,tsum_fintype]
 simp only [DivIndex.coeff,tsum_div_const, ← Finset.sum_div]
lemma packet_norm_of_mult (hf:BVSignal f)
  (hm : ∀ (r:Irr Gal(K/ℚ)) (y:ℝ),(mult r y:ℤ)=signedOrder r (center y)):
  ‖packet K f‖ ^ 2=spectralEnergy K f:=by
 rw [spectralEnergy, ← hf.packet_hasSum_norm.tsum_eq,
  hf.packet_hasSum_norm.summable.tsum_prod,tsum_fintype]
 simp [DivIndex.coeff,tsum_div_const, ← Finset.sum_div, ← hm]
end BVSignal
namespace BVTest
open BVSignal
variable {f h:Gal(K/ℚ) → ℝ → ℝ}
lemma packet_apply (hf:BVTest f) (i:DivIndex K):
  packet K f i=i.weight•fourier i.1 f (center i.2):=
 (of_bvTest hf).packet_apply i
lemma packet_add (hf:BVTest f) (hh:BVTest h):
  packet K (f+h)=packet K f+packet K h:=
 (of_bvTest hf).packet_add (of_bvTest hh)
lemma packet_smul (hf:BVTest f) (c:ℝ):packet K (c•f)=c•packet K f:=
 (of_bvTest hf).packet_smul c
lemma packet_sum {ι:Type*} {s:Finset ι} {f:ι → Gal(K/ℚ) → ℝ → ℝ}
  (hf : ∀ i∈s,BVTest (f i)):
  packet K (∑ i∈s,f i) = ∑ i∈s,packet K (f i):=
 DivArray.ext fun i ↦ by
  rw [DivArray.sum_apply,(BVTest.sum hf).packet_apply,fourier_sum hf,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ ((hf j hj).packet_apply i).symm
end BVTest
end CurveBSD.BSD.P1
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
namespace BSD.P2.Tape
open H
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {w v:ℝ}
private lemma red_slotRadix_zero_active (B:FreqBox) (t:Tint) (r)
  (act:B.Active r w) (h:w≤v)
  {d:Depth A} (hd:d≤A.shiftP r (B.digitDur r (v-w))):
  d.redMap (T.slotRadix r w v (B.chorus t))=0:=by
 have:Epi (d.redMap (T.eval w (B.chorus t))):=by
  have:=T.iso_red_toSlot_chorus B t act hd
  rw [eval,Depth.redMap_comp]
  infer_instance
 rw [← cancel_epi (d.redMap (T.eval w (B.chorus t))),comp_zero, ← Depth.redMap_comp,
  (T.spoken_chorus B t).eval_slotRadix r h,eval,Depth.redMap_comp,Depth.redMap_comp,
  ← Category.assoc]
 refine (congrArg (· ≫ d.redMap (T.toSlot v (B.chorus t))) ?_).trans zero_comp
 rw [← Subobject.image_le_kernel_iff,Depth.kernel_redMap_faceπ,T.kernel_chorus,
  Depth.redMap_image,T.image_radix r h]
 exact T.spec_digit_whole r B t (sub_le_self _ act.pos.le) hd
lemma red_slotRadix_zero_chorus (B:FreqBox) (t:Tint) (r)
  (h:w≤v) {d:Depth A} (hd:d≤A.shiftP r (B.digitDur r (v-w))):
  d.redMap (T.slotRadix r w v (B.chorus t))=0:=by
 obtain ⟨q,n⟩:=exists_ne r
 let w':=max w (B.h*logPeriod r)
 let u:=w'+(v-w)
 have act:B.Active r w':=le_max_right ..
 have k:v≤u:=by
  have:w≤w':=le_max_left ..
  unfold u; linarith
 have he:v-w=u-w':=by unfold u; ring
 have hp:=T.sharp_chorus B t
 have:=hp.iso_red_slotRadix q k (fun D => (A.shiftP_coprm n.symm _ D).of_le_left hd)
 rw [← cancel_mono (d.redMap (T.slotRadix q v u (B.chorus t))),zero_comp, ← Depth.redMap_comp,
  hp.slotRadix_comm r q h k he,Depth.redMap_comp,
  T.red_slotRadix_zero_active B t r act (show w'≤u by linarith) (by rw [← he]; exact hd),
  comp_zero]
lemma red_slotRadix_zero_pulse (B:FreqBox) (F:Level) (g:F.G) (r)
  (h:w≤v) {d:Depth A} (hd:d≤A.shiftP r (B.digitDur r (v-w))):
  d.redMap (T.slotRadix r w v (B.pulse F g))=0:=by
 rw [← B.chorus_single]
 exact T.red_slotRadix_zero_chorus B _ r h hd
variable {T} {p q:Profile}
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.H.Gates
section
lemma slot_cases (i j:Slot):j=i∨j=i+1∨j=i+2:=by
 fin_cases i <;> fin_cases j <;> decide
lemma next_ne (i:Slot):i+1≠i:=by fin_cases i <;> decide
lemma last_ne (i:Slot):i+2≠i:=by fin_cases i <;> decide
lemma last_next (i:Slot):i+2≠i+1:=by fin_cases i <;> decide
lemma univ_slot (i:Slot):(Finset.univ:Finset Slot)={i,i+1,i+2}:=by
 ext j; simpa using (slot_cases i j)
lemma sum_slot {R:Type*} [AddCommMonoid R] (i:Slot) (x:Triple R):
  ∑ j,x j=x i+(x (i+1)+x (i+2)):=by
 rw [univ_slot i,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
 · simpa only [Finset.mem_singleton] using (last_next i).symm
 · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
   exact ⟨(next_ne i).symm,(last_ne i).symm⟩
lemma prod_slot {R:Type*} [CommMonoid R] (i:Slot) (x:Triple R):
  ∏ j,x j=x i*(x (i+1)*x (i+2)):=
 sum_slot i (fun j => Additive.ofMul (x j))
def tri {R:Type} [AddCommGroup R] (f:Triple R → R)
  (add : ∀ m i x y,f (Function.update m i (x+y)) =
   f (Function.update m i x)+f (Function.update m i y)):Tri R:=
 .mk' f add (by
  intro m i c x
  let u:R →+ R:={
   toFun:=fun y => f (Function.update m i y)
   map_zero':=by simpa using add m i 0 0
   map_add':=add m i }
  exact map_zsmul u c x)
variable {R:Type} [CommRing R] [Spectra R]
def Colored (F:Tri R):=
 ∀ (g:ScaleInk R) (w:Triple ℕ) (x:Triple R),
  (∀ i,g (w i) (x i)) → g (∑ i,w i) (F x)
namespace Knob
variable (k:Knob)
def arm (I:Band) (c:Cue) (i:Slot):Tri R:=
 tri (fun x => k.kernel I c (x i) (x (i+1)*x (i+2))) (by
  intro m j x y
  rcases slot_cases i j with rfl|rfl|rfl
  · simp [(k.lace I c).add_left]
  · simp [add_mul,(k.lace I c).add_right]
  · simp [mul_add,(k.lace I c).add_right])
lemma arm_eval (I c i) (x:Triple R):
  k.arm I c i x=k.kernel I c (x i) (x (i+1)*x (i+2)):=rfl
def residual (I:Band) (c:Cue):Tri R:=
 .mkPiAlgebra ℤ Slot R - ∑ i,k.arm I c i
lemma residual_eval (I c) (x:Triple R):
  k.residual I c x=(∏ i,x i) - ∑ i,k.kernel I c (x i) (x (i+1)*x (i+2)):=by
 simp [residual,arm_eval]
lemma colored (I c):Colored (R:=R) (k.residual I c):=by
 intro g w x hx
 rw [residual_eval]
 apply Ink.sub
 · rw [prod_slot 0,sum_slot 0]
   exact g.mix _ _ (hx _) (g.mix _ _ (hx _) (hx _))
 · apply Ink.sum
   intro i _
   rw [sum_slot i]
   exact (k.lace _ _).mix (g.mix _ _) (hx _) (g.mix _ _ (hx _) (hx _))
end Knob
structure Witness (L:Set Line) (x:Triple R) (z:Tone) (u:Triple Tone):Prop where
 live (i):Live L (x i) (u i)
 r_eq:z.r = ∑ i,(u i).r
 s_eq (l:Line) (hl:l∈L) (s:Triple ℝ) (hs : ∀ i,(u i).s l=s i):
  z.s l=((∑ i,s i:ℝ):EReal)
open Spectral
variable [Spectral R]
private lemma witness {L} (x:Triple R) (i) {z a b:Tone}
  (ha:Live L (x i) a) (hb:Live L (x (i+1)*x (i+2)) b) (sum:Sums L z a b):
  ∃ u,Witness L x z u∧u i=a:=by
 obtain ⟨v,w,hv,hw,t⟩:=live_mul hb
 let u:=fun j => if j=i then a else if j=i+1 then v else w
 have h0:u i=a:=ite_eq_left rfl
 have h1:u (i+1)=v:=by simp [u]
 have h2:u (i+2)=w:=by simp [u]
 refine ⟨u,⟨?_,?_,?_⟩,h0⟩
 · intro j
   rcases slot_cases i j with e|e|e <;> rw [e]
   · rwa [h0]
   · rwa [h1]
   · rwa [h2]
 · rw [sum_slot i,h0,h1,h2,sum.r_eq,t.r_eq]
 · intro l hl s hs
   rw [sum_slot i]
   exact sum.s_eq l hl _ _ (h0 ▸ hs i)
    (t.s_eq l hl _ _ (h1 ▸ hs (i+1)) (h2 ▸ hs (i+2)))
lemma Knob.residual_live (k:Knob) {L} (hf:Free L {6})
  {I c} {x:Triple R} {z} (v:Live L (k.residual I c x) z) (i:Slot):
  ∃ u,Witness L x z u ∧
   ((u i).r≤(k.mid I).b ∨ ∃ j,j≠i∧(k.mid I).a≤(u j).r):=by
 rw [k.residual_eval,prod_slot i,
  ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub] at v
 rcases live_sub v with h|h
 · obtain ⟨a,b,ha,hb,s,p⟩:=k.sub_kernel_live hf h
   obtain ⟨u,w,rfl⟩:=witness x i ha hb s
   exact ⟨_,w,.inl p⟩
 · obtain ⟨j,hj,h⟩:=live_sum h
   obtain ⟨a,b,ha,hb,s,p⟩:=k.kernel_live hf h
   obtain ⟨u,w,rfl⟩:=witness x j ha hb s
   exact ⟨_,w,.inr ⟨j,(Finset.mem_erase.mp hj).1,p⟩⟩
end
section
open Spectral
variable {R:Type} [CommRing R] [Spectra R]
def Trim (x y:R):=
 ∀ L z,Live L x z → Live L y z
def Knob.Allowed (k:Knob) (f:Frac):=
 ∀ i,f i≤k.t+20*k.h ∨ ∃ j,j≠i∧k.t-20*k.h≤f j
def NearFrac (h:ℝ) (I:Band) (f r:ℝ):=
 (f-2*h)*I.a≤r∧r≤(f+2*h)*I.a
variable {α ι:Type}
structure Law (k:Knob) (I:Band) [Fintype ι] (x:α → R)
  (f:ι → Frac) (out:ι → Triple α → R) where
 cue:Cue
 part:ι → Slot → α → R
 proj (d i):Fan.Projected x (part d i)
 form:ι → Tri R
 color (d):Colored (form d)
 pay (d q):listen I (out d q)=form d (fun i => part d i (q i))
 sum (ops:Triple (R →+ R)) (q:Triple α):
  ∑ d,form d (fun i => ops i (part d i (q i))) =
   listen I (k.residual I cue (fun i => ops i (x (q i))))
 fires (d) (q:Triple α) (v:Triple R)
   (cut : ∀ i,Trim (v i) (part d i (q i))) (nz:form d v≠0):
  k.Allowed (f d) ∧
   ∀ i, ∃ z,Live ∅ (v i) z∧NearFrac k.h I (f d i) z.r
structure Hoard (α W:Type) where
 deck:Deck
 frac:deck → Frac
 out:deck → Triple α → W
def Hoard.Valid {W:Type} [CommRing W] (H:Hoard α W) (k:Knob)
  (x:α → W) (t:Test W):=
 ∀ I,Thin k.h I → Nonempty (Law k I (fun a => t (x a))
  H.frac (fun d q => t (H.out d q)))
namespace Trim
variable {x y z:R}
lemma refl (x:R):Trim x x:=fun _ _ => id
lemma trans (h:Trim x y) (g:Trim y z):Trim x z:=fun _ _ v => g _ _ (h _ _ v)
variable [Spectral R]
protected lemma sub (h:Trim x z) (g:Trim y z):Trim (x-y) z:=
 fun L u v => (live_sub v).elim (h L u) (g L u)
protected lemma lo (x:R) (b):Trim (lo b x) x:=
 fun _ _ v => (live_lo v).1
protected lemma listen (x:R) (I):Trim (listen I x) x:=
 fun _ _ v => (live_listen v).1
end Trim
namespace Law
variable [Fintype ι]
variable {k:Knob} {I:Band} {x:α → R} {f:ι → Frac} {out}
variable (L:Law k I x f out)
lemma sum_pay (q:Triple α):
  listen I (∑ d,out d q) =
  listen I (k.residual I L.cue (fun i => x (q i))):=by
 simp only [map_sum,L.pay]
 exact L.sum (fun _ => .id _) q
lemma part_ink {g:Ink R} {a J} (hx:g (listen J (x a))) (d i):
  g (listen J (L.part d i a)):=by
 obtain ⟨p,s,e⟩:=L.proj d i J
 rw [e]
 exact s.on_ink hx
end Law
end
section
variable {R:Type} [CommRing R] [Spectra R]
variable {k:Knob} {I:Band} {α ι:Type} [Fintype ι]
variable {x:α → R} {f:ι → Frac} {out}
lemma tri_eq {R:Type} [AddCommGroup R] (F:Tri R) (a b:Triple R)
  (h : ∀ (c:Triple R),(∀ i,c i=a i∨c i=b i) →
   ∀ i,F (Function.update c i (a i-b i))=0):
  F a=F b:=by
 let mix (s:Finset Slot):Triple R:=fun i => if i∈s then a i else b i
 have step (s:Finset Slot):F (mix s)=F b:=by
  induction s using Finset.induction_on with
  | empty => simp [mix]
  | insert i s hi ih =>
    have p:=h (mix s) (by intro j; unfold mix; split <;> simp) i
    have new:Function.update (mix s) i (a i)=mix (insert i s):=by
     funext j
     by_cases e:j=i <;> simp [mix,e]
    have old:Function.update (mix s) i (b i)=mix s:=by
     rw [show b i=mix s i by simp [mix,hi],Function.update_eq_self]
    rw [F.map_update_sub,new,old,ih] at p
    exact sub_eq_zero.mp p
 simpa [mix] using step Finset.univ
variable [Spectral R]
lemma Law.form_eq (L:Law k I x f out) (d) (q:Triple α) (a b:Triple R)
  (ha : ∀ i,Trim (a i) (L.part d i (q i)))
  (hb : ∀ i,Trim (b i) (L.part d i (q i)))
  (diff : ∀ i z,Live ∅ (a i-b i) z → ¬ NearFrac k.h I (f d i) z.r):
  L.form d a=L.form d b:=by
 refine tri_eq _ _ _ ?_
 intro c hc i
 by_contra nz
 have cut (j):Trim (Function.update c i (a i-b i) j) (L.part d j (q j)):=by
  by_cases e:j=i
  · rw [e,Function.update_self]; exact (ha i).sub (hb i)
  rw [Function.update_of_ne e]
  rcases hc j with u|v
  · rw [u]; exact ha j
  · rw [v]; exact hb j
 obtain ⟨z,hz,n⟩:=(L.fires _ _ _ cut nz).2 i
 rw [Function.update_self] at hz
 exact diff i z hz n
end
namespace Cubic
def vote (f:Frac):Slot:=(Finset.univ.exists_min_image f.val Finset.univ_nonempty).choose
lemma vote_le (f:Frac) (i:Slot):f (vote f)≤f i:=
 (Finset.univ.exists_min_image f.val Finset.univ_nonempty).choose_spec.2 i
  (Finset.mem_univ _)
def line (h:ℝ) (I:Band):=(1/3-100*h)*I.a
def Balanced (h:ℝ) (f:Frac):=1/3-200*h≤f (vote f)
variable {k:Knob} {f:Frac} {I:Band} {i:Slot}
private lemma two_low {j} (ht:k.t=1/3)
  (ok:k.Allowed f)
  (a:f i<k.t-20*k.h) (b:f j<k.t-20*k.h):
  i=j:=by
 have no (c) (h:f (c+1)<k.t-20*k.h) (g:f (c+2)<k.t-20*k.h):False:=by
  rcases ok c with r|⟨e,ne,r⟩
  · have s:=f.sum
    rw [sum_slot c] at s
    linarith [k.pos]
  rcases slot_cases c e with e'|rfl|rfl
  · exact ne e'
  · exact h.not_ge r
  · exact g.not_ge r
 rcases slot_cases i j with rfl|rfl|rfl
 · rfl
 · specialize no (i+2)
   rw [show i+2+1=i by fin_cases i <;> decide,show i+2+2=i+1 by fin_cases i <;> decide] at no
   exact (no a b).elim
 · specialize no (i+1)
   rw [show i+1+1=i+2 by fin_cases i <;> decide,show i+1+2=i by fin_cases i <;> decide] at no
   exact (no b a).elim
lemma low_votes (ht:k.t=1/3) (ok:k.Allowed f)
  {r} (n:NearFrac k.h I (f i) r) (h:r≤line k.h I):
  vote f=i:=by
 have e:f i-2*k.h≤1/3-100*k.h:=
  le_of_mul_le_mul_right (n.1.trans h) I.pos
 have a:f i<k.t-20*k.h:=by linarith [k.pos]
 exact two_low ht ok ((vote_le f i).trans_lt a) a
variable {h:ℝ} {J:Band} {r:ℝ}
lemma high_balanced (p:0<h) (n:NearFrac h I (f (vote f)) r)
  (a:line h I≤r):Balanced h f:=by
 have e:1/3-100*h≤f (vote f)+2*h:=
  le_of_mul_le_mul_right (a.trans n.2) I.pos
 unfold Balanced; linarith
lemma Balanced.inside (t:Balanced h f) (p:0<h) (w:Spans 3 h I J)
  (n:NearFrac h I (f i) r):J.a<r∧r<J.b:=by
 have b (j):1/3-200*h≤f j:=le_trans t (vote_le f j)
 have s:=f.sum
 rw [sum_slot i] at s
 obtain ⟨a,c⟩:=w
 norm_num at a c
 exact ⟨(a.trans_lt (mul_lt_mul_of_pos_right (by linarith [b i]) I.pos)).trans_le n.1,
  n.2.trans_lt ((mul_lt_mul_of_pos_right (by linarith [b (i+1),b (i+2)]) I.pos).trans_le c)⟩
variable {R:Type} [CommRing R] [Spectra R]
def low (h:ℝ) (I:Band) (i j:Slot):R →+ R:=
 if j=i then lo (line h I) else .id R
open Spectral
variable [Spectral R]
lemma trim_low (h I i j) (x:R):Trim (low h I i j x) x:=by
 unfold low; split
 · exact .lo _ _
 · exact .refl _
variable {α ι:Type} [Fintype ι] {x:α → R} {frac:ι → Frac} {out}
variable (L:Law k I x frac out) (d:ι) (q:Triple α)
lemma nonwinner_low (ht:k.t=1/3)
  (ne:vote (frac d)≠i)
  (v:Triple R) (hv : ∀ j,Trim (v j) (L.part d j (q j))):
  L.form d (fun j => low k.h I i j (v j))=0:=by
 by_contra nz
 obtain ⟨ok,all⟩:=L.fires _ _ _
  (fun j => (trim_low _ _ _ _ _).trans (hv j)) nz
 obtain ⟨z,hz,n⟩:=all i
 rw [low,ite_eq_left rfl] at hz
 exact ne (low_votes ht ok n (live_lo hz).2)
lemma winner_low (unbal : ¬ Balanced k.h (frac d))
  (v:Triple R) (hv : ∀ j,Trim (v j) (L.part d j (q j))):
  L.form d v=L.form d (fun j => low k.h I (vote (frac d)) j (v j)):=by
 refine L.form_eq d q _ _ hv
  (fun j => (trim_low _ _ _ _ _).trans (hv j)) ?_
 intro j z hz n
 rw [low] at hz
 split at hz
 · subst j
   rw [← upper_apply] at hz
   exact unbal (high_balanced k.pos n (live_upper hz).2)
 · simp [live_zero] at hz
lemma balanced_no_gap (bal:Balanced k.h (frac d))
  (w:Spans 3 k.h I J) (ops:Triple (R →+ R))
  (tr : ∀ i v,Trim (ops i v) v):
  L.form d (fun j => ops j (L.part d j (q j))) =
  L.form d (fun j => ops j (listen J (L.part d j (q j)))):=by
 refine L.form_eq d q _ _ (fun j => tr j _)
  (fun j => (tr j _).trans (.listen _ _)) ?_
 intro j z hz n
 rw [← map_sub] at hz
 obtain ⟨a,b⟩:=bal.inside k.pos w n
 exact (live_rest (tr j _ _ _ hz)).2.elim a.not_ge b.not_ge
omit [Spectral R] in
def delta (J:Band) (ops:Triple (R →+ R)):=
 L.form d (fun j => ops j (L.part d j (q j))) -
  L.form d (fun j => ops j (listen J (L.part d j (q j))))
lemma vote_rule (ht:k.t=1/3) (w:Spans 3 k.h I J) (i:Slot):
  (if vote (frac d)=i then delta L d q J (fun _ => .id R) else 0) =
   delta L d q J (low k.h I i):=by
 unfold delta
 split
 · subst i
   by_cases b:Balanced k.h (frac d)
   · rw [balanced_no_gap L d q b w (fun _ => .id R) (fun _ _ => .refl _),
      balanced_no_gap L d q b w (low k.h I (vote (frac d))) (trim_low _ _ _),sub_self,sub_self]
   · simp only [AddMonoidHom.id_apply]
     exact congrArg₂ (· - ·)
      (winner_low L d q b _ (fun _ => .refl _))
      (winner_low L d q b _ (fun _ => .listen _ _))
 · rename_i ne
   rw [nonwinner_low L d q ht ne (fun j => L.part d j (q j)) (fun _ => .refl _),
    nonwinner_low L d q ht ne (fun j => listen J (L.part d j (q j)))
     (fun _ => .listen _ _),sub_self]
end CurveBSD.BSD.H.Gates.Cubic
section
open Filter
namespace CurveBSD.BSD.H.Gates
structure Comb (T:ℝ) where
 pos:0<T
 grid:Mesh (Span.full T pos.le)
 fine (i):(grid.cell i).width≤1/T
 axes:List Auxiliary
 mem (j:Auxiliary):j∈axes
 length:axes.length=6
namespace Comb
variable {T h:ℝ} (C:Comb T)
def deck:=C.grid.deck C.axes
def frac (p:Patch h T) (d:C.deck):=
 p.nominal (C.grid.mark C.axes d)
variable {R:Type} [CommRing R] [Spectra R]
def lens (p:Patch h T) (d:C.deck) (δ:ℝ):R →+ R:=
 C.grid.op p.line δ C.axes d
lemma lens_stroke (p:Patch h T) (d δ):
  Stroke Set.univ (C.lens (R:=R) p d δ):=
 C.grid.stroke _ _ _ _
variable (k:Knob)
def tile (p:Patch k.h T) (d:C.deck) (I:Band) (c:Cue):Tri R:=
 ((C.lens p d c.2).comp (listen I)).toIntLinearMap.compMultilinearMap
  (k.residual I c)
lemma tile_eval (p:Patch k.h T) (d I c) (v:Triple R):
  C.tile k p d I c v=C.lens p d c.2 (listen I (k.residual I c v)):=rfl
lemma tile_color (p:Patch k.h T) (d I c):
  Colored (C.tile (R:=R) k p d I c):=by
 intro g w v hyp
 rw [C.tile_eval]
 exact (C.lens_stroke ..).on_ink ((g _).listen (k.colored I c g _ _ hyp) _)
lemma tile_sum (p:Patch k.h T) (I c) (v:Triple R):
  ∑ d,C.tile k p d I c v=listen I (k.residual I c v):=
 C.grid.sum p.line c.2 _ _
open Spectral
variable [Spectral R] {v:Triple R} {z:Tone} {u:Triple Tone}
private lemma slope (p:Patch h T) (w:Witness p.chart v z u)
  (vi : ∀ i,p.Inside i (v i)) (f:Frac) (ef : ∀ i,f i*z.r=(u i).r) (j):
  ∃ s:ℝ,z.s (p.line j)=s ∧
   f.mean (fun i => (p.cell j i).a) * z.r ≤ s ∧
   s≤f.mean (fun i => (p.cell j i).b)*z.r:=by
 choose s e a b using fun i => (vi i j).real (w.live i) (p.mem j)
 refine ⟨_,w.s_eq _ (p.mem j) s e, ?_, ?_⟩
 · rw [Frac.mean,Finset.sum_mul]
   exact Finset.sum_le_sum fun i _ => by rw [mul_assoc,ef]; exact a i
 · rw [Frac.mean,Finset.sum_mul]
   exact Finset.sum_le_sum fun i _ => by rw [mul_assoc,ef]; exact b i
private lemma recovered (p:Patch h T) (w:Witness p.chart v z u)
  (vi : ∀ i,p.Inside i (v i)) (f:Frac) (ef : ∀ i,f i*z.r=(u i).r)
  {x:R} {d δ}
  (hx:Live p.chart (C.lens p d δ x) z)
  (hz:0<z.r) (hd:0<δ) (tiny:δ≤(1/T)*z.r) (i):
  |f i-C.frac p d i| ≤ h:=by
 refine p.nominal_close ?_ i
 intro j
 obtain ⟨s,es,a,b⟩:=slope p w vi f ef j
 have lo : -T * z.r ≤ s :=
  (mul_le_mul_of_nonneg_right
   ((f.mean_const (-T)).symm.le.trans (f.mean_mono (fun i => (p.bound j i).1))) hz.le).trans a
 have hi:s≤T*z.r:=
  b.trans (mul_le_mul_of_nonneg_right
   ((f.mean_mono (fun i => (p.bound j i).2)).trans (f.mean_const T).le) hz.le)
 obtain ⟨cellA,cellB⟩:=C.grid.bounds p.mem hx hd (C.mem j) C.fine es lo hi
 have eq:2/T=1/T+1/T:=by ring
 constructor
 · rw [eq]
   exact le_of_mul_le_mul_right (by linarith only [a,cellB,tiny]) hz
 · exact (le_of_mul_le_mul_right (cellA.trans b) hz).trans
    (le_add_of_nonneg_right (div_nonneg (by norm_num) C.pos.le))
private lemma near (p:Patch h T) (w:Witness p.chart v z u)
  (vi : ∀ i,p.Inside i (v i)) {x:R} {d δ}
  (hx:Live p.chart (C.lens p d δ x) z)
  {I:Band} (hi:Thin h I) (hr:z.r∈Set.Icc I.a I.b)
  (hd:0<δ) (tiny:δ≤(1/T)*z.r) (i):
  NearFrac h I (C.frac p d i) (u i).r:=by
 have hz:=I.pos.trans_le hr.1
 let f:Frac:={
  val:=fun i => (u i).r/z.r
  nn:=fun i => div_nonneg (live_nonneg (w.live i)) hz.le
  sum:=by
   rw [← Finset.sum_div,← w.r_eq,div_self hz.ne'] }
 have ef (j):f j*z.r=(u j).r:=div_mul_cancel₀ _ hz.ne'
 obtain ⟨a,b⟩:=abs_le.mp (C.recovered p w vi f ef hx hz hd tiny i)
 have g:0≤h:=by linarith
 rw [← ef]
 constructor
 · exact (mul_le_mul_of_nonneg_right (by linarith:C.frac p d i-2*h≤f i)
    I.pos.le).trans (mul_le_mul_of_nonneg_left hr.1 (f.nn i))
 · calc
    _≤f i*((1+h)*I.a):=mul_le_mul_of_nonneg_left (hr.2.trans hi) (f.nn i)
    _≤_:=by
     rw [← mul_assoc]
     exact mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_right (f.le_one i) g]) I.pos.le
lemma tile_fires (p:Patch k.h T)
  (vi : ∀ i,p.Inside i (v i)) {d I} {c:Cue}
  (hi:Thin k.h I) (hc:c.2∈Set.Ioo 0 ((1/T)*I.a))
  (nz:C.tile k p d I c v≠0):
  k.Allowed (C.frac p d) ∧
   ∀ i, ∃ z,Live ∅ (v i) z∧NearFrac k.h I (C.frac p d i) z.r:=by
 rw [C.tile_eval, ← (C.lens_stroke ..).listen_comm] at nz
 obtain ⟨w,lw,hr⟩:=listen_live p.compat nz
 have tiny:c.2≤(1/T)*w.r:=hc.2.le.trans
  (mul_le_mul_of_nonneg_left hr.1 (one_div_nonneg.mpr C.pos.le))
 have live:=C.grid.live p.mem lw
 constructor
 · intro i
   obtain ⟨a,wa,r⟩:=k.residual_live p.free live i
   have n:=C.near p wa vi lw hi hr hc.1 tiny
   rcases r with r | ⟨j,ne,r⟩
   · have t:C.frac p d i-2*k.h≤k.t+10*k.h:=
      le_of_mul_le_mul_right ((n i).1.trans r) I.pos
     exact .inl (by linarith [k.pos])
   · have t:k.t-10*k.h≤C.frac p d j+2*k.h:=
      le_of_mul_le_mul_right (r.trans (n j).2) I.pos
     exact .inr ⟨j,ne,by linarith [k.pos]⟩
 · intro i
   obtain ⟨a,wa,-⟩:=k.residual_live p.free live i
   exact ⟨a i,live_restrict (Set.empty_subset _) (wa.live i),
    C.near p wa vi lw hi hr hc.1 tiny i⟩
open Fan Filter Topology
def Filled (p:Patch k.h T) (d:C.deck) (v:Triple R) (y:R):=
 ∀ I,Thin k.h I → ∀ᶠ c in cues,
  listen I y=C.tile k p d I c v
variable {W:Type} [CommRing W] {α ι:Type} [Fintype α] [Fintype ι]
lemma assemble (p:ι → Patch k.h T) (out:(ι×C.deck) → Triple α → W)
  {x:α → W} {s:ι → Scene W α} {u}
  (sc:Scatter u (Scene.mk Set.univ (fun _ => x)) s)
  (fit : ∀ i,FitsPatch (s i) (p i))
  {t:Test W} (ht:t∈u)
  (fill : ∀ (d:ι×C.deck) q,C.Filled k (p d.1) d.2 ((s d.1).vec t q) (t (out d q))):
  (Hoard.mk (Deck.of (ι×C.deck)) (fun d:ι×C.deck => C.frac (p d.1) d.2) out).Valid
   k x t:=by
 intro I hi
 have hc : ∀ᶠ c in cues,c.2∈Set.Ioo 0 ((1/T)*I.a):=
  cues_small (Ioo_mem_nhdsGT (mul_pos (one_div_pos.mpr C.pos) I.pos))
 obtain ⟨c,cc,e⟩:=(hc.and (eventually_all.mpr fun d =>
  eventually_all.mpr fun q => fill d q I hi)).exists
 have h:t∈(Scene.mk Set.univ (fun _ => x)).tests∩u:=⟨Set.mem_univ _,ht⟩
 change Nonempty (Law k I (fun a => t (x a))
  (fun d:ι×C.deck => C.frac (p d.1) d.2) (fun d q => t (out d q)))
 refine ⟨{
  cue:=c
  part:=fun d i a => t ((s d.1).data i a)
  proj:=fun d => sc.proj t h d.1
  form:=fun d => C.tile k (p d.1) d.2 I c
  color:=fun _ => C.tile_color k _ _ I c
  pay:=e
  sum := ?_
  fires:=fun d q v cut nz =>
   C.tile_fires k _ (fun i =>
    (fit d.1 t (sc.tests d.1 h) i (q i)).of_live (cut i)) hi cc nz
  }⟩
 intro ops q
 rw [Fintype.sum_prod_type]
 simp only [C.tile_sum, ← map_sum]
 exact congrArg (listen I) (sc.sum t h
  ((k.residual I c).compLinearMap (fun i => (ops i).toIntLinearMap)) q)
end Comb
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.H.Row
section
open Mat
open scoped Classical
variable {J R α β:Type} [CommRing R] {A B C D:Shape J}
namespace Mat
section
variable (s:Finset α) (f:α → Mat A B R)
@[simp] theorem sum_apply (j:J):
  (∑ i∈s,f i) j = ∑ i∈s,f i j:=by
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem sum_mm (x:Mat B C R):
  (Mat.mm (∑ i∈s,f i) x) = ∑ i∈s,(Mat.mm (f i) x):=by
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem mm_sum (x:Mat C A R):
  (Mat.mm x (∑ i∈s,f i)) = ∑ i∈s,(Mat.mm x (f i)):=by
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem sum_kron (x:Mat C D R):
  (Mat.kron (∑ i∈s,f i) x) = ∑ i∈s,(Mat.kron (f i) x):=by
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem kron_sum (x:Mat C D R):
  (Mat.kron x (∑ i∈s,f i)) = ∑ i∈s,(Mat.kron x (f i)):=by
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem tr_sum:(∑ i∈s,f i).tr = ∑ i∈s,(f i).tr:=by
 induction s using Finset.induction_on <;> simp [*]
end
abbrev gray (α:Type) [Fintype α]:Shape J := .const α
variable [Fintype α] [Fintype β]
def stem (i:α):Mat (gray α:Shape J) 1 R:=
 graph R (fun _ _ => i)
@[simp] theorem stem_unit (i:Unit):(stem i:Mat (1:Shape J) 1 R)=1:=graph_id
@[simp] theorem tr_stem [DecidableEq α] (i j:α):
  (Mat.mm ((stem i).tr) (stem j))=if i=j then (1:Mat (1:Shape J) 1 R) else 0:=by
 apply Mat.ext; intro k a b
 rw [mm_apply,stem,tr_graph_mm_apply,stem]
 cases a; cases b; simp [graph]
 split_ifs <;> simp_all
def ink (x:Mat (gray α:Shape J) (gray β) R) (i:α) (j:β):J → R:=
 fun u => x u i j
lemma mark (x:Mat (gray α:Shape J) (gray β) R) (i j):
  (Mat.mm ((stem i).tr) ((Mat.mm x (stem j))))=ink x i j•1:=by
 apply Mat.ext; intro u a b
 rw [mm_apply,stem,tr_graph_mm_apply,mm_apply,stem,mm_graph_apply]
 cases a; cases b; simp [ink]
def slot (A:Shape J) (i:α):Mat (A*gray α) A R:=
 graph R (fun _ a => (a,i))
lemma slot_eq (i:α):
  slot (R:=R) A i =
   (Mat.mm ((Mat.kron (1:Mat A A R) (stem i))) (((Reindex.unitR A).mat R).tr)):=by
 rw [← graph_id,stem,kron_graph,Reindex.tr_mat,Reindex.mat,graph_comp]; rfl
@[simp] theorem tr_slot [DecidableEq α] (i j:α):
  (Mat.mm ((slot (R:=R) A i).tr) (slot A j))=if i=j then 1 else 0:=by
 rw [slot_eq,slot_eq,tr_mm,tr_tr,tr_kron,mm_assoc,
  ← mm_assoc _ _ ((Reindex.unitR A).mat R).tr,kron_mm,tr_stem]; split <;> simp
lemma slot_kron (x:Mat A B R) (i:α):
  (Mat.mm ((Mat.kron x ((1:Mat (gray α) (gray α) R)))) (slot B i))=(Mat.mm (slot A i) x):=by
 rw [slot_eq,slot_eq,← mm_assoc,kron_mm,mm_assoc]
 conv_rhs =>
  rw [← mm_one x, ← Reindex.xs (Reindex.unitR B),
   ← mm_assoc x, ← Reindex.unitR_nat]
 rw [Reindex.tr_mat,Reindex.tr_mat,mm_assoc,Reindex.sx_assoc,
  ← mm_assoc,kron_mm]
 simp
end Mat
variable {K:Type} [Field K] {m:Hub J K}
variable {F:Col m A} {G:Col m B}
lemma Col.Free.sum {f:α → Mat A B K} (h : ∀ i,F.Free G (f i)) (s:Finset α):
  F.Free G (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact Col.free_zero ..
 | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
lemma Hub.OK.sum {f:α → Mat A B K} (h : ∀ i,m.OK (f i)) (s:Finset α):
  m.OK (∑ i∈s,f i):=Col.Free.sum h s
lemma Pulse.FiniteBid.sum {r:Pulse m} {f:α → Mat A B K}
  (h : ∀ i,r.FiniteBid F G (f i)) (s:Finset α):
  r.FiniteBid F G (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact r.finite_zero ..
 | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
variable [Fintype α]
lemma Mat.stem_total : ∑ i:α,(Mat.mm ((stem i:Mat (gray α:Shape J) 1 R)) ((stem i).tr))=1:=by
 apply Mat.ext; intro j a b
 simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,stem,graph]
 split_ifs <;> grind
variable (m) in
lemma Hub.ok_stem (i:α):m.OK (stem i):=m.ok_graph _
variable (m) in
lemma Hub.ok_slot (i:α):m.OK (slot A i):=m.ok_graph _
lemma Col.free_slot (F:Col m A) (i:α):
  (F.prod (m.here (gray α))).Free F (slot A i):=by
 rw [slot_eq]
 exact (F.free_one.kron (m.ok_stem i).free).mm (F.free_unitR _).tr
lemma Lot.fits_gray (α:Type) [Fintype α]:
  (1:Lot J).Fits (gray α):=Lot.fits (c:=Fintype.card α)
 (fun _ => (mul_one _).symm)
lemma Hub.OK.finite {x:Mat (gray α) A K} (h:m.OK x) (r:Pulse m):
  r.FiniteBid (m.here (gray α)) (m.here A) x:=by
 rw [← one_mm x,← stem_total,sum_mm]
 refine .sum (fun i => ?_) _
 rw [mm_assoc,← one_mm ((Mat.mm ((stem i).tr) x))]
 exact (r.finite_unit.right ((m.ok_stem i).tr.mm h).free).left (m.ok_stem i).free
lemma Pulse.sound {x:β → Mat (gray α) A K} (r:Pulse m) (h : ∀ i,m.OK (x i)):
  r.Sound (m.here (gray α)) (m.here A) x:=⟨fun i => (h i).finite r⟩
end
namespace Pinboard
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
structure Press (P Q:Slot) (F:Col m A) (G:Col m B) where
 tag:Type
 [finite:Fintype tag]
 [ne:Nonempty tag]
 π:tag → Q ≃ P
 mat:tag → Mat A B K
 free (i):F.Free G (mat i)
noncomputable instance projection2378L33p1:BsdAux.TypeOf (@Press.finite) := @Press.finite
noncomputable instance projection2378L33p2:BsdAux.TypeOf (@Press.ne) := @Press.ne
namespace Press
def basic (a:Q ≃ P) {x} (h:F.Free G x):Press P Q F G:=
 ⟨Unit,fun _ => a,fun _ => x,fun _ => h⟩
abbrev comp (u:Press P Q F G) (v:Press Q R G H):Press P R F H:=
 ⟨u.tag×v.tag,fun (i,j) => (v.π j).trans (u.π i),fun (i,j) => (Mat.mm (u.mat i) (v.mat j)),
  fun _ => (u.free _).mm (v.free _)⟩
abbrev pair (u:Press P Q F G) (v:Press P Q H L):
  Press P Q (F.sum H) (G.sum L):=
 ⟨u.tag⊕v.tag,Sum.elim u.π v.π,Sum.elim
  (fun i => (Mat.mm (inl _ _ _) ((Mat.mm (u.mat i) (fst _ _ _)))))
  (fun j => (Mat.mm (inr _ _ _) ((Mat.mm (v.mat j) (snd _ _ _))))),by
   rintro (i|j)
   · exact (F.free_inl _).mm ((u.free i).mm (G.free_fst _))
   · exact (F.free_inr _).mm ((v.free j).mm (G.free_snd _))⟩
abbrev tail (u:Press P Q F G) (R:Slot) (H:Col m C):
  Press (P+R) (Q+R) (F.prod H) (G.prod H):=
 ⟨u.tag,fun i => Slot.plus (u.π i) (.refl _),fun i => (Mat.kron (u.mat i) 1),
  fun i => (u.free i).kron H.free_one⟩
end Press
def Cut (x:Sheet r I P) (y:Sheet r I Q):=
 ∃ (l:Press P Q x.F y.F) (b:Press P Q x.G y.G), ∀ s,
  x s = ∑ i, ∑ j,(Mat.mm (l.mat i) ((Mat.mm (y (s.via (l.π i) (b.π j))) ((b.mat j).tr))))
namespace Cut
variable {x x':Sheet r I P} {y y':Sheet r I Q} {z:Sheet r I R}
lemma card (h:Cut x y):Fintype.card P=Fintype.card Q:=
 let ⟨l,_,_⟩:=h
 Fintype.card_congr (l.π (Classical.ofNonempty)).symm
lemma route (a b:Q ≃ P) {u v} (hu:x.F.Free y.F u) (hv:y.G.Free x.G v)
  (h : ∀ s,x s=(Mat.mm u ((Mat.mm (y (s.via a b)) v)))):
  Cut x y:=⟨.basic a hu,.basic b hv.tr,by
   intro s
   change x s = ∑ _i:Unit, ∑ _j:Unit,(Mat.mm u ((Mat.mm (y (s.via a b)) v.tr.tr)))
   simp [h]⟩
lemma plain {u v} (hu:x.F.Free x'.F u) (hv:x'.G.Free x.G v)
  (h : ∀ s,x s=(Mat.mm u ((Mat.mm (x' s) v)))):Cut x x':=
 route (.refl _) (.refl _) hu hv h
lemma refl (x:Sheet r I P):Cut x x:=
 plain x.F.free_one x.G.free_one (by simp)
lemma trans (h:Cut x y) (k:Cut y z):Cut x z:=by
 obtain ⟨l,b,h⟩:=h; obtain ⟨t,c,k⟩:=k
 refine ⟨l.comp t,b.comp c,fun s => ?_⟩
 dsimp [Press.comp]
 simp [h,k,Stitch.via_via,Fintype.sum_prod_type]
 exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
lemma pair (h:Cut x y) (k:Cut x' y'):Cut (x.pair x') (y.pair y'):=by
 obtain ⟨l,b,h⟩:=h; obtain ⟨t,c,k⟩:=k
 refine ⟨l.pair t,b.pair c,fun s => ?_⟩
 dsimp [Press.pair]
 simp
 apply ext_rows <;> simp [h,k]
lemma tail (h:Cut x y) (z:Sheet r I R):Cut (x.join z) (y.join z):=by
 obtain ⟨l,b,h⟩:=h
 refine ⟨l.tail R z.F,b.tail R z.G,fun s => ?_⟩
 by_cases e : ∃ t u,Stitch.cat t u=s
 · obtain ⟨t,u,rfl⟩:=e
   simp [Press.tail,h,kron_mm]
 rw [Sheet.join_zero _ _ e]
 symm
 refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
 rw [Sheet.join_zero]; simp
 rintro ⟨t,u,r⟩
 have v:=(Stitch.via_eq ..).mp r.symm
 apply e
 exact ⟨_,_,(Stitch.cat_via t u (l.π i).symm (b.π j).symm (.refl _) (.refl _)).symm.trans v.symm⟩
end Cut
end
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
structure Bundle (r:Pulse m) (I:Type) where
 slot:Slot
 sheet:Sheet r I slot
instance:Preorder (Bundle r I) where
 le x y:=Cut x.sheet y.sheet
 le_refl _:=Cut.refl _
 le_trans _ _ _:=Cut.trans
def Strip (r:Pulse m) (I:Type):=Antisymmetrization (Bundle r I) (· ≤ ·)
instance:PartialOrder (Strip r I):=by unfold Strip; infer_instance
def Sheet.cl (x:Sheet r I P):Strip r I:=
 toAntisymmetrization (α:=Bundle r I) (· ≤ ·) ⟨P,x⟩
lemma Strip.ind {p:Strip r I → Prop} (z:Strip r I)
  (h : ∀ P (x:Sheet r I P),p x.cl):p z:=
 Antisymmetrization.ind (· ≤ ·) (fun w => h w.slot w.sheet) z
lemma cut {x:Sheet r I P} {y:Sheet r I Q}:
  x.cl≤y.cl ↔ Cut x y:=Iff.rfl
namespace Sheet
variable (x:Sheet r I P) (y:Sheet r I Q)
lemma align (a b:P ≃ Q) {u v} (hu:y.F.Free x.F u) (hv:y.G.Free x.G v)
  (u':(Mat.mm u.tr u)=1) (v':(Mat.mm v.tr v)=1)
  (h : ∀ s,y s=(Mat.mm u ((Mat.mm (x (s.via a b)) v.tr)))):
  x.cl=y.cl:=by
 apply le_antisymm _ (cut.mpr (.route a b hu hv.tr h))
 rw [cut]
 apply Cut.route a.symm b.symm hu.tr hv
 intro s; rw [h]; simp [v']
 rw [← mm_assoc,u',one_mm]
lemma perm (a b:P ≃ Q) (e:Reindex x.a y.a) (f:Reindex x.b y.b)
  (he:y.F.Free x.F (e.mat K)) (hf:y.G.Free x.G (f.mat K))
  (h : ∀ s,(Mat.mm (e.mat K) (x (s.via a b)))=(Mat.mm (y s) (f.mat K))):
  x.cl=y.cl:=by
 apply align _ _ a b he hf (by simp) (by simp)
 intro; rw [← mm_assoc,h]; simp
private lemma comm:(x.join y).cl=(y.join x).cl:=by
 let a:=Slot.swap P Q
 refine perm _ _ a a _ _ (x.F.free_swap y.F) (x.G.free_swap y.G) ?_
 intro s
 by_cases h : ∃ t u,Stitch.cat t u=s
 · obtain ⟨t,u,rfl⟩:=h
   rw [Stitch.cat_swap,join_cat,join_cat,Reindex.swap_nat]
 have k : ¬∃ t u,Stitch.cat t u=s.via a a:=by
  rintro ⟨t,u,p⟩
  exact h ⟨u,t,((Stitch.via_eq ..).mp p.symm |>.trans (Stitch.cat_swap u t)).symm⟩
 rw [join_zero _ _ h,join_zero _ _ k,mm_zero,zero_mm]
private lemma unit:(join (P:=0) 1 x).cl=x.cl:=
 perm _ _ (Slot.erase P) (Slot.erase P) _ _
  (x.F.free_unitL _) (x.G.free_unitL _) (fun s => by
   rw [Stitch.cat_zero,join_cat]
   exact Reindex.unitL_nat _)
private lemma assoc (z:Sheet r I R):
  ((x.join y).join z).cl=(x.join (y.join z)).cl:=by
 let a:=Slot.assoc P Q R
 refine perm _ _ a a _ _ (x.F.free_assoc y.F z.F) (x.G.free_assoc y.G z.G) ?_
 intro s
 by_cases h : ∃ t u v,Stitch.cat t (Stitch.cat u v)=s
 · obtain ⟨t,u,v,rfl⟩:=h
   rw [Stitch.cat_assoc,join_cat,join_cat,join_cat,join_cat]
   exact Reindex.assoc_nat ..
 have hl:(x.join y).join z (s.via a a)=0:=by
  by_contra k
  obtain ⟨w,v,e,f,_⟩:=support _ _ k
  obtain ⟨t,u,rfl,-⟩:=support _ _ f
  apply h
  exact ⟨t,u,v,by rw [(Stitch.via_eq ..).mp e.symm, ← Stitch.cat_assoc,Stitch.via_symm]⟩
 have hr:x.join (y.join z) s=0:=by
  by_contra k
  obtain ⟨t,w,e,_,f⟩:=support _ _ k
  obtain ⟨u,v,rfl,-⟩:=support _ _ f
  exact h ⟨t,u,v,e⟩
 rw [hl,hr,mm_zero,zero_mm]
end Sheet
lemma join_mono {x:Sheet r I P} {x':Sheet r I P'} {y:Sheet r I Q} {y':Sheet r I Q'}
  (h:x.cl≤x'.cl) (k:y.cl≤y'.cl):
  (x.join y).cl≤(x'.join y').cl:=by
 apply (cut.mpr ((cut.mp h).tail y)).trans
 rw [Sheet.comm x',Sheet.comm x']
 exact cut.mpr ((cut.mp k).tail x')
instance:One (Strip r I):=⟨(1:Sheet r I 0).cl⟩
instance:Mul (Strip r I):=⟨Quotient.lift₂
 (fun a b => (a.sheet.join b.sheet).cl)
 (fun _ _ _ _ h k => le_antisymm (join_mono h.1 k.1) (join_mono h.2 k.2))⟩
@[simp] theorem Sheet.cl_join (x:Sheet r I P) (y:Sheet r I Q):
  (x.join y).cl=x.cl*y.cl:=rfl
@[simp] theorem Sheet.cl_one:(1:Sheet r I 0).cl=1:=rfl
namespace Strip
instance:CommMonoid (Strip r I) where
 mul_comm x y:=by
  induction x using Strip.ind; induction y using Strip.ind; exact Sheet.comm ..
 one_mul x:=by induction x using Strip.ind; exact Sheet.unit _
 mul_one x:=by induction x using Strip.ind; exact (Sheet.comm ..).trans (Sheet.unit _)
 mul_assoc x y z:=by
  induction x using Strip.ind; induction y using Strip.ind; induction z using Strip.ind
  exact Sheet.assoc ..
instance:IsOrderedMonoid (Strip r I) where
 mul_le_mul_left x y h z:=by
  induction x using Strip.ind; induction y using Strip.ind; induction z using Strip.ind
  exact join_mono h le_rfl
def degree:Strip r I → ℕ:=Quotient.lift
 (fun a => Fintype.card a.slot) (fun _ _ h => Cut.card h.1)
lemma degree_mul (x y:Strip r I):(x*y).degree=x.degree+y.degree:=by
 induction x using Strip.ind; induction y using Strip.ind; exact Fintype.card_sum
@[simp] theorem degree_cl (x:Sheet r I P):x.cl.degree=Fintype.card P:=rfl
inductive Stair:Strip r I → Strip r I → Strip r I → Prop
 | of {P:Slot} (x y:Sheet r I P):Stair x.cl y.cl (x.pair y).cl
variable {x y z x' y' z':Strip r I}
lemma Stair.mono (h:Stair x y z) (k:Stair x' y' z')
  (a:x≤x') (b:y≤y'):z≤z':=by
 cases h; cases k; exact Cut.pair a b
lemma Stair.unique (h:Stair x y z) (k:Stair x y z'):z=z':=
 le_antisymm (h.mono k le_rfl le_rfl) (k.mono h le_rfl le_rfl)
lemma Stair.times (h:Stair x y z) (w:Strip r I):Stair (x*w) (y*w) (z*w):=by
 obtain ⟨x,y⟩:=h
 induction w using Strip.ind; rename_i w
 simp only [← Sheet.cl_join]
 convert Stair.of (x.join w) (y.join w) using 1
 refine Sheet.align _ _ (.refl _) (.refl _) (x.F.free_splitR y.F w.F)
  (x.G.free_splitR y.G w.G) (splitR_cancel ..) (splitR_cancel ..) ?_
 intro s; rw [Stitch.via_refl]
 change bidi (x.join w s) (y.join w s)=_
 by_cases e : ∃ t u,Stitch.cat t u=s
 · obtain ⟨t,u,rfl⟩:=e; rw [Sheet.join_cat,Sheet.join_cat,Sheet.join_cat]
   exact (splitR_bidi ..).symm
 rw [Sheet.join_zero _ _ e,Sheet.join_zero _ _ e,Sheet.join_zero _ _ e,zero_mm,
  mm_zero,bidi_zero]
end Strip
end
end CurveBSD.BSD.H.Row.Pinboard
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
noncomputable local instance projection1618L29p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1618L29p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
lemma incl_inverts:U.bddLen.null.isoModSerre.IsInvertedBy (U.Bounded.ι ⋙ U.rawQ):=by
 apply Serre.inverts_of_kills
 intro X hX
 change U.bddLen X=0 at hX
 change IsZero (U.rawQ.obj X.obj)
 rw [← elen_eq_zero,elen_rawQ, ← ofReal_bddLen,hX,ENNReal.ofReal_zero]
abbrev incl:U.UL ⥤ U.Raw where
 obj X:=⟨X.rep⟩
 map:=(U.desc _ U.incl_inverts).map
 map_id:=(U.desc _ U.incl_inverts).map_id
 map_comp:=(U.desc _ U.incl_inverts).map_comp
@[simp] lemma incl_obj_rep (X:U.UL):(U.incl.obj X).rep=X.rep:=rfl
lemma incl_map_arrow (X Y:U.UL) (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.incl.map (U.arrow X Y f)=U.rawArrow (U.incl.obj X) (U.incl.obj Y) f:=
 U.desc_arrow _ U.incl_inverts X Y f
lemma Q_incl:U.Q ⋙ U.incl=U.Bounded.ι ⋙ U.rawQ:=
 U.Q_desc _ U.incl_inverts
instance:U.incl.Additive:=
 inferInstanceAs ((U.desc _ U.incl_inverts).Additive)
instance:PreservesFiniteLimits U.incl:=
 inferInstanceAs (PreservesFiniteLimits (U.desc _ U.incl_inverts))
instance:PreservesFiniteColimits U.incl:=
 inferInstanceAs (PreservesFiniteColimits (U.desc _ U.incl_inverts))
lemma elen_incl (X:U.UL):elen (U.incl.obj X)=ENNReal.ofReal (len X):=
 (U.elen_rawQ X.rep).trans (U.ofReal_len X).symm
open Subobject
instance:U.incl.Faithful:=by
 apply Serre.faithful_of_detects_zero
 intro X hX
 rw [← elen_eq_zero,elen_incl,ENNReal.ofReal_eq_zero] at hX
 exact (len_eq_zero).mp (le_antisymm hX (len_nonneg _))
lemma incl_subobjectSurjective:U.incl.SubobjectSurjective:=by
 apply Functor.SubobjectSurjective.of_comp U.Q
 rw [Q_incl]
 exact Functor.SubobjectSurjective.comp (fun _ => ambient_surjective)
  U.rawQ_subobjectSurjective
instance:U.incl.Full:=U.incl_subobjectSurjective.full_of_faithful
lemma esize_fmap_incl {X:U.UL} (S:Subobject X):
  esize (S.fmap U.incl)=ENNReal.ofReal (size S):=by
 rw [fmap_eq_mk,esize_mk,elen_incl]
 rfl
lemma edefect_fmap_incl {X:U.UL} (S T:Subobject X):
  edefect (S.fmap U.incl) (T.fmap U.incl)=ENNReal.ofReal (dirDist S T):=by
 rw [← pull_proj_bot T,pull_bot,fmap_kernel, ← esize_push_eq_edefect, ← fmap_push,
  esize_fmap_incl,size_push_eq_dirDist]
lemma incl_mapQ {X Y:U.Bdd} (f:X ⟶ Y):
  U.incl.map (U.Q.map f)=U.rawQ.map f.hom:=
 U.desc_map _ U.incl_inverts f
lemma fmap_incl_fmapQ {X:U.Bdd} (S:Subobject X):
  (S.fmap U.Q).fmap U.incl=S.ambient.fmap U.rawQ:=by
 rw [fmap_def _ S,fmap_image,incl_mapQ,ambient_eq_image,fmap_image]
lemma fmap_incl_cut (X:U.UL) (S : ∀ i,Subobject (X.rep i)):
  (U.cut X S).fmap U.incl=U.rawCut (U.incl.obj X) S:=by
 rw [cut_def,rawCut_def]
 erw [U.fmap_incl_fmapQ]
 exact congrArg (fmap U.rawQ) (ambient_fromAmbient X.family (Subobject.pi S))
lemma bounded_raw_iff (X:U.Raw):U.Bounded X.rep ↔ elen X ≠ ∞ := by
 rw [bounded_iff, ← U.elen_rawQ]
lemma finite_incl (X:U.UL):elen (U.incl.obj X) ≠ ∞ := by
 rw [elen_incl]
 exact ENNReal.ofReal_ne_top
abbrev toFin:U.UL ⥤ LengthInf.Fin U.Raw where
 obj X:=⟨U.incl.obj X,U.finite_incl X⟩
 map f:=⟨U.incl.map f⟩
 map_id X:=InducedCategory.hom_ext (U.incl.map_id X)
 map_comp f g:=InducedCategory.hom_ext (U.incl.map_comp f g)
@[simp] lemma toFin_obj (X):(U.toFin.obj X).obj=U.incl.obj X:=rfl
@[simp] lemma toFin_map {X Y} (f:X ⟶ Y):(U.toFin.map f).hom=U.incl.map f:=rfl
abbrev fromFinObj (X:LengthInf.Fin U.Raw):U.UL:=
 ⟨X.obj.rep,(U.bounded_raw_iff _).mpr X.property⟩
abbrev fromFin:LengthInf.Fin U.Raw ⥤ U.UL where
 obj:=U.fromFinObj
 map f:=U.incl.preimage f.hom
 map_id _:=Functor.preimage_id
 map_comp {X Y Z} f g:=Functor.preimage_comp (F:=U.incl)
  (X:=U.fromFinObj X) (Y:=U.fromFinObj Y) (Z:=U.fromFinObj Z) f.hom g.hom
@[simp] lemma fromFin_obj_rep (X):(U.fromFin.obj X).rep=X.obj.rep:=rfl
lemma incl_fromFin_map {X Y} (f:X ⟶ Y):U.incl.map (U.fromFin.map f)=f.hom:=
 U.incl.map_preimage _
@[simp] lemma toFin_fromFin_map {X Y} (f:X ⟶ Y):
  U.toFin.map (U.fromFin.map f)=f:=by
 apply InducedCategory.hom_ext
 exact U.incl_fromFin_map f
@[simp] lemma fromFin_toFin_map {X Y} (f:X ⟶ Y):
  U.fromFin.map (U.toFin.map f)=f:=
 U.incl.preimage_map f
def finEquivalence:U.UL ≌ LengthInf.Fin U.Raw where
 functor:=U.toFin
 inverse:=U.fromFin
 unitIso:=NatIso.ofComponents (fun X => Iso.refl X) (by
  intro X Y f
  change f ≫ 𝟙 Y=𝟙 X ≫ U.fromFin.map (U.toFin.map f)
  rw [Category.comp_id,Category.id_comp,fromFin_toFin_map])
 counitIso:=NatIso.ofComponents (fun X => Iso.refl X) (by
  intro X Y f
  change U.toFin.map (U.fromFin.map f) ≫ 𝟙 Y=𝟙 X ≫ f
  erw [Category.comp_id,Category.id_comp,toFin_fromFin_map])
 functor_unitIso_comp X:=by
  change U.toFin.map (𝟙 X) ≫ 𝟙 _=_
  rw [U.toFin.map_id,Category.id_comp]
instance:U.toFin.IsEquivalence:=
 inferInstanceAs U.finEquivalence.functor.IsEquivalence
instance:U.fromFin.IsEquivalence:=
 inferInstanceAs U.finEquivalence.inverse.IsEquivalence
instance:U.toFin.Additive:=U.toFin.additive_of_preserves_binary_products
instance:U.fromFin.Additive:=U.fromFin.additive_of_preserves_binary_products
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable (X Y Z:U.UL)
@[simp] lemma arrow_id:U.arrow X X (fun i => 𝟙 (X.rep i))=𝟙 X:=
 U.Q.map_id X.family
lemma arrow_comp_arrow (f : ∀ i,X.rep i ⟶ Y.rep i)
  (g : ∀ i,Y.rep i ⟶ Z.rep i):
  U.arrow X Y f ≫ U.arrow Y Z g=U.arrow X Z (fun i => f i ≫ g i):=
 (U.Q.map_comp (show X.family ⟶ Y.family from ⟨f⟩)
  (show Y.family ⟶ Z.family from ⟨g⟩)).symm
lemma arrow_comp_arrow_assoc (f : ∀ i,X.rep i ⟶ Y.rep i) (g : ∀ i,Y.rep i ⟶ Z.rep i)
  {BXZ} (BXw:_ ⟶ BXZ):
  U.arrow X Y f ≫ U.arrow Y Z g ≫ BXw=U.arrow X Z (fun i => f i ≫ g i) ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_comp_arrow <;> assumption
@[simp] lemma arrow_zero:U.arrow X Y (fun _ => 0)=0:=
 U.Q.map_zero X.family Y.family
lemma arrow_add (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.arrow X Y (fun i => f i+g i)=U.arrow X Y f+U.arrow X Y g:=
 U.Q.map_add
def arrowAdd:(∀ i,X.rep i ⟶ Y.rep i) →+ (X ⟶ Y) where
 toFun:=U.arrow X Y
 map_zero':=U.arrow_zero X Y
 map_add':=U.arrow_add X Y
lemma arrow_sub (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.arrow X Y (fun i => f i-g i)=U.arrow X Y f-U.arrow X Y g:=
 map_sub (U.arrowAdd X Y) f g
open Subobject
lemma cut_evalPi (S:Subobject X.family):
  U.cut X S.ambient.evalPi=S.fmap U.Q:=by
 rw [cut_def,pi_evalPi]
 rw [← ambientOrderIso_apply,OrderIso.symm_apply_apply]
lemma cut_surjective:Function.Surjective (U.cut X):=by
 intro S
 obtain ⟨T,h⟩:=U.Q_subobjectSurjective X.family S
 exact ⟨T.ambient.evalPi,(U.cut_evalPi X T).trans h⟩
@[simp] lemma cut_top:U.cut X (fun _ => ⊤)=⊤:=by
 apply fmap_injective U.incl
 rw [fmap_top,fmap_incl_cut]
 exact U.rawCut_top (U.incl.obj X)
@[simp] lemma cut_bot:U.cut X (fun _ => ⊥)=⊥:=by
 apply fmap_injective U.incl
 rw [fmap_bot,fmap_incl_cut]
 exact U.rawCut_bot (U.incl.obj X)
lemma cut_sup (S T : ∀ i,Subobject (X.rep i)):
  U.cut X (fun i => S i⊔T i)=U.cut X S⊔U.cut X T:=by
 apply fmap_injective U.incl
 rw [fmap_sup,fmap_incl_cut,fmap_incl_cut,fmap_incl_cut]
 exact U.rawCut_sup (U.incl.obj X) S T
lemma cut_inf (S T : ∀ i,Subobject (X.rep i)):
  U.cut X (fun i => S i⊓T i)=U.cut X S⊓U.cut X T:=by
 apply fmap_injective U.incl
 rw [fmap_inf,fmap_incl_cut,fmap_incl_cut,fmap_incl_cut]
 exact U.rawCut_inf (U.incl.obj X) S T
lemma cut_image (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.cut Y (fun i => imageSubobject (f i))=imageSubobject (U.arrow X Y f):=by
 apply fmap_injective U.incl
 rw [fmap_image,incl_map_arrow,fmap_incl_cut]
 exact U.rawCut_image (U.incl.obj X) (U.incl.obj Y) f
lemma cut_kernel (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.cut X (fun i => kernelSubobject (f i))=kernelSubobject (U.arrow X Y f):=by
 apply fmap_injective U.incl
 rw [fmap_kernel,fmap_incl_cut]
 exact (U.rawCut_kernel (U.incl.obj X) (U.incl.obj Y) f).trans
  (congrArg (fun b:U.incl.obj X ⟶ U.incl.obj Y => kernelSubobject b) (U.incl_map_arrow X Y f).symm)
lemma cut_push (f : ∀ i,X.rep i ⟶ Y.rep i) (S : ∀ i,Subobject (X.rep i)):
  U.cut Y (fun i => (S i).push (f i)) =
   (U.cut X S).push (U.arrow X Y f):=by
 apply fmap_injective U.incl
 rw [fmap_push,incl_map_arrow,fmap_incl_cut,fmap_incl_cut]
 exact U.rawCut_push (U.incl.obj X) (U.incl.obj Y) f S
lemma cut_pull (f : ∀ i,X.rep i ⟶ Y.rep i) (S : ∀ i,Subobject (Y.rep i)):
  U.cut X (fun i => (S i).pull (f i)) =
   (U.cut Y S).pull (U.arrow X Y f):=by
 apply fmap_injective U.incl
 rw [fmap_pull,incl_map_arrow,fmap_incl_cut,fmap_incl_cut]
 exact U.rawCut_pull (U.incl.obj X) (U.incl.obj Y) f S
lemma tendsto_size (S : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (ENNReal.ofReal (size (U.cut X S)))):=by
 rw [← U.esize_fmap_incl,fmap_incl_cut]
 exact U.tendsto_esize (U.incl.obj X) S
lemma tendsto_dirDist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u
   (𝓝 (ENNReal.ofReal (dirDist (U.cut X S) (U.cut X T)))):=by
 rw [← U.edefect_fmap_incl,fmap_incl_cut,fmap_incl_cut]
 exact U.tendsto_edefect (U.incl.obj X) S T
lemma tendsto_dist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).defect (S i) (T i)+(U.L i).defect (T i) (S i)) U.u
   (𝓝 (ENNReal.ofReal (dist (U.cut X S) (U.cut X T)))):=by
 rw [dist_eq_dirDist_add,ENNReal.ofReal_add (dirDist_nonneg ..) (dirDist_nonneg ..)]
 exact (U.tendsto_dirDist X S T).add (U.tendsto_dirDist X T S)
lemma cut_le_iff (S T : ∀ i,Subobject (X.rep i)):
  U.cut X S≤U.cut X T ↔
   Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0):=by
 rw [← fmap_le_fmap_iff U.incl,fmap_incl_cut,fmap_incl_cut]
 exact U.rawCut_le_iff (U.incl.obj X) S T
lemma arrow_eq_zero_iff (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.arrow X Y f=0 ↔ Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 0):=by
 rw [← U.incl.map_eq_zero_iff,incl_map_arrow]
 exact U.rawArrow_eq_zero_iff (U.incl.obj X) (U.incl.obj Y) f
lemma arrow_eq_iff (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.arrow X Y f=U.arrow X Y g ↔
   Tendsto (fun i => (U.L i).rk (f i-g i)) U.u (𝓝 0):=by
 rw [← sub_eq_zero, ← arrow_sub,arrow_eq_zero_iff]
lemma cut_le {S T : ∀ i,Subobject (X.rep i)}
  (h : ∀ᶠ i in U.u,S i≤T i):U.cut X S≤U.cut X T:=
 (U.cut_le_iff X S T).mpr <|
  tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).defect_of_le hi).symm)
lemma cut_congr {S T : ∀ i,Subobject (X.rep i)}
  (h : ∀ᶠ i in U.u,S i=T i):U.cut X S=U.cut X T:=
 le_antisymm (U.cut_le X (h.mono fun _ hi => hi.le))
  (U.cut_le X (h.mono fun _ hi => hi.ge))
lemma arrow_congr {f g : ∀ i,X.rep i ⟶ Y.rep i}
  (h : ∀ᶠ i in U.u,f i=g i):U.arrow X Y f=U.arrow X Y g:=by
 rw [arrow_eq_iff]
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [h] with i hi
 rw [hi,sub_self,Len.rk_zero]
lemma mono_arrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,Mono (f i)):
  Mono (U.arrow X Y f):=by
 rw [← kernel_eq_bot_iff, ← cut_kernel, ← U.cut_bot X]
 exact U.cut_congr X (h.mono fun _ hi => kernel_eq_bot_iff.mpr hi)
lemma epi_arrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,Epi (f i)):
  Epi (U.arrow X Y f):=by
 rw [← image_eq_top_iff, ← cut_image, ← U.cut_top Y]
 exact U.cut_congr Y (h.mono fun _ hi => image_eq_top_iff.mpr hi)
lemma isIso_arrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,IsIso (f i)):
  IsIso (U.arrow X Y f):=
 (isIso_iff_mono_and_epi _).mpr
  ⟨U.mono_arrow X Y (by filter_upwards [h]; intros; infer_instance),
   U.epi_arrow X Y (by filter_upwards [h]; intros; infer_instance)⟩
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,Mono (f i)]:
  Mono (U.arrow X Y f):=
 U.mono_arrow X Y (Eventually.of_forall h)
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,Epi (f i)]:
  Epi (U.arrow X Y f):=
 U.epi_arrow X Y (Eventually.of_forall h)
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,IsIso (f i)]:
  IsIso (U.arrow X Y f):=
 U.isIso_arrow X Y (Eventually.of_forall h)
def iso (e : ∀ i,X.rep i ≅ Y.rep i):X ≅ Y where
 hom:=U.arrow X Y fun i => (e i).hom
 inv:=U.arrow Y X fun i => (e i).inv
 hom_inv_id:=by rw [arrow_comp_arrow]; simp
 inv_hom_id:=by rw [arrow_comp_arrow]; simp
def arrowOn {p:I → Prop} (_h : ∀ᶠ i in U.u,p i)
  (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)):X ⟶ Y:=by
 classical
 exact U.arrow X Y fun i => if hi:p i then f i hi else 0
section
variable {p:I → Prop} (h : ∀ᶠ i in U.u,p i)
lemma arrowOn_exists (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)):
  ∃ g : ∀ i,X.rep i ⟶ Y.rep i,
   U.arrowOn X Y h f=U.arrow X Y g ∧ ∀ i hi,f i hi=g i:=by
 unfold arrowOn
 exact ⟨_,rfl,fun i hi => (dite_eq_left hi).symm⟩
lemma arrowOn_eq {f : ∀ i,p i → (X.rep i ⟶ Y.rep i)} {g : ∀ i,X.rep i ⟶ Y.rep i}
  (hg : ∀ᶠ i in U.u, ∀ hi,f i hi=g i):
  U.arrowOn X Y h f=U.arrow X Y g:=by
 obtain ⟨_,e,k⟩:=U.arrowOn_exists X Y h f
 exact e.trans (U.arrow_congr X Y
  ((h.and hg).mono fun i hi => (k i hi.1).symm.trans (hi.2 hi.1)))
lemma arrowOn_comp_arrowOn
  (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)) (g : ∀ i,p i → (Y.rep i ⟶ Z.rep i)):
  U.arrowOn X Y h f ≫ U.arrowOn Y Z h g =
   U.arrowOn X Z h (fun i hi => f i hi ≫ g i hi):=by
 obtain ⟨_,e,k⟩:=U.arrowOn_exists X Y h f
 obtain ⟨_,d,l⟩:=U.arrowOn_exists Y Z h g
 rw [e,d,arrow_comp_arrow]
 exact (U.arrowOn_eq X Z h (Eventually.of_forall fun i hi => by rw [k,l])).symm
@[simp] lemma arrowOn_id:
  U.arrowOn X X h (fun _ _ => 𝟙 _)=𝟙 X:=by
 rw [← U.arrow_id X]
 exact U.arrowOn_eq X X h (Eventually.of_forall fun _ _ => rfl)
def isoOn (e : ∀ i,p i → (X.rep i ≅ Y.rep i)):X ≅ Y where
 hom:=U.arrowOn X Y h fun i hi => (e i hi).hom
 inv:=U.arrowOn Y X h fun i hi => (e i hi).inv
 hom_inv_id:=by rw [arrowOn_comp_arrowOn]; simp
 inv_hom_id:=by rw [arrowOn_comp_arrowOn]; simp
end
def identify (h : ∀ᶠ i in U.u,X.rep i=Y.rep i):X ≅ Y:=
 U.isoOn X Y h fun _ hi => eqToIso hi
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable {U} {X Y Z : ∀ i,C i}
namespace Bounded
lemma ne_top (hX:U.Bounded X):U.piLen X ≠ ∞ := hX
lemma of_tendsto {a:ℝ≥0∞} (ha:a ≠ ∞)
  (h:Tendsto (fun i => U.L i (X i)) U.u (𝓝 a)):U.Bounded X:=by
 rw [bounded_iff,tendsto_nhds_unique (U.tendsto_piLen X) h]
 exact ha
lemma of_bound {a:ℝ≥0∞} (ha:a ≠ ∞) (h : ∀ᶠ i in U.u,U.L i (X i)≤a):
  U.Bounded X:=
 ne_top_of_le_ne_top ha (le_of_tendsto (U.tendsto_piLen X) h)
lemma exists_bound (hX:U.Bounded X):
  ∃ a:ℝ≥0∞, a ≠ ∞ ∧ ∀ᶠ i in U.u,U.L i (X i)≤a:=by
 obtain ⟨a,h,ha⟩:=exists_between (lt_top_iff_ne_top.mpr hX.ne_top)
 exact ⟨a,ha.ne,(U.tendsto_piLen X).eventually (ge_mem_nhds h)⟩
variable {J:Type*}
end Bounded
variable (U)
def UniformlyBounded:ObjectProperty (∀ i,C i):=
 fun X => ∃ a:ℝ≥0∞, a ≠ ∞ ∧ ∀ i,U.L i (X i)≤a
lemma uniform_le:U.UniformlyBounded≤U.Bounded:=
 fun _ ⟨_,ha,h⟩ => Bounded.of_bound ha (Eventually.of_forall h)
open scoped ZeroObject
instance:U.UniformlyBounded.IsSerreClass where
 exists_zero:=⟨(fun _ => 0),Pi.isZero_iff.mpr (fun _ => isZero_zero _),
  0,ENNReal.zero_ne_top,fun i => (U.L i).len_zero.le⟩
 prop_of_mono f hf:=by
  have:=(Pi.mono_iff f).mp hf
  rintro ⟨_,ha,h⟩
  exact ⟨_,ha,fun i => ((U.L i).len_le_of_mono (f i)).trans (h i)⟩
 prop_of_epi f hf:=by
  have:=(Pi.epi_iff f).mp hf
  rintro ⟨_,ha,h⟩
  exact ⟨_,ha,fun i => ((U.L i).len_le_of_epi (f i)).trans (h i)⟩
 prop_X₂_of_shortExact h:=by
  rintro ⟨_,ha,hx⟩ ⟨_,hb,hz⟩
  exact ⟨_,ENNReal.add_ne_top.mpr ⟨ha,hb⟩,fun i =>
   ((U.L i).len_shortExact ((Pi.shortExact_iff _).mp h i)).le.trans
    (add_le_add (hx i) (hz i))⟩
lemma exists_uniform (h:U.Bounded X):
  ∃ Y,U.UniformlyBounded Y ∧ ∀ᶠ i in U.u,Y i=X i:=by
 obtain ⟨a,ha,hx⟩:=h.exists_bound
 classical
 refine ⟨fun i => if U.L i (X i)≤a then X i else 0,⟨a,ha, ?_⟩,hx.mono fun _ hi => ite_eq_left hi⟩
 intro i
 dsimp only
 split
 · assumption
 · rw [Len.len_zero]
   exact bot_le
abbrev UniformCat:=U.UniformlyBounded.FullSubcategory
def uniformInclusion:U.UniformCat ⥤ U.Bdd:=
 U.Bounded.lift U.UniformlyBounded.ι fun Y => U.uniform_le _ Y.property
instance:PreservesFiniteLimits U.uniformInclusion:=by
 unfold uniformInclusion
 infer_instance
instance:PreservesFiniteColimits U.uniformInclusion:=by
 unfold uniformInclusion
 infer_instance
lemma uniformInclusion_subobjectSurjective:U.uniformInclusion.SubobjectSurjective:=by
 intro Y S
 obtain ⟨T,h⟩:=Subobject.ambient_surjective (X:=Y) S.ambient
 refine ⟨T,Subobject.ambient_injective ?_⟩
 rw [Subobject.ambient, ← Subobject.fmap_comp]
 exact h
def uniformLen:Len U.UniformCat ℝ:=
 U.bddLen.precomp U.uniformInclusion
def uniformQ:U.UniformCat ⥤ U.UL:=
 U.uniformInclusion ⋙ U.Q
instance:PreservesFiniteLimits U.uniformQ:=
 comp_preservesFiniteLimits _ _
instance:PreservesFiniteColimits U.uniformQ:=
 comp_preservesFiniteColimits _ _
instance:U.uniformQ.EssSurj where
 mem_essImage X:=by
  obtain ⟨Y,hY,h⟩:=U.exists_uniform X.bounded
  exact ⟨⟨Y,hY⟩,⟨U.identify _ X h⟩⟩
lemma len_uniformQ (X):len (U.uniformQ.obj X)=U.uniformLen X:=U.len_Q _
instance:U.uniformQ.IsLocalization U.uniformLen.null.isoModSerre:=by
 rw [Serre.isLocalization_iff]
 refine ⟨inferInstance,
  U.uniformInclusion_subobjectSurjective.comp U.Q_subobjectSurjective,fun X => ?_⟩
 rw [← len_eq_zero,len_uniformQ]
 rfl
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
lemma tendsto_real {a:ℝ} (ha:0≤a) {g:I → ℝ≥0∞}
  (hg:Tendsto g U.u (𝓝 (ENNReal.ofReal a))) {f:I → ℝ}
  (h : ∀ᶠ i in U.u,0≤f i∧g i=ENNReal.ofReal (f i)):
  Tendsto f U.u (𝓝 a):=by
 have k:=(ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hg
 rw [ENNReal.toReal_ofReal ha] at k
 apply k.congr'
 filter_upwards [h] with i hi
 simp [hi.2,ENNReal.toReal_ofReal hi.1]
lemma bounded_iff_real (X : ∀ i,C i) (f:I → ℝ)
  (h : ∀ᶠ i in U.u,U.L i (X i)=ENNReal.ofReal (f i)):
  U.Bounded X ↔ ∃ a:ℝ, ∀ᶠ i in U.u,f i≤a:=by
 constructor
 · intro hX
   obtain ⟨a,ha,k⟩:=hX.exists_bound
   use a.toReal
   filter_upwards [h,k] with i hi ki
   rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hi,ENNReal.ofReal_toReal ha]
   exact ki
 · rintro ⟨a,k⟩
   apply Bounded.of_bound (a:=ENNReal.ofReal a) ENNReal.ofReal_ne_top
   filter_upwards [h,k] with i hi ki
   rw [hi]
   exact ENNReal.ofReal_le_ofReal ki
variable [∀ i,Length (C i)]
def ScaledBy (w:I → ℝ):Prop:=
 ∀ᶠ i in U.u,0≤w i ∧ ∀ A:C i,U.L i A=ENNReal.ofReal (w i*len A)
namespace ScaledBy
variable {U} {w:I → ℝ} (h:U.ScaledBy w)
include h
variable (X Y:U.UL)
lemma tendsto_len:
  Tendsto (fun i => w i*len (X.rep i)) U.u (𝓝 (len X)):=
 U.tendsto_real (len_nonneg _) (U.tendsto_len X)
  (h.mono fun _ hi => ⟨mul_nonneg hi.1 (len_nonneg _),hi.2 _⟩)
lemma tendsto_size (S : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => w i*size (S i)) U.u (𝓝 (size (U.cut X S))):=
 U.tendsto_real (size_nonneg _) (U.tendsto_size X S)
  (h.mono fun i hi => ⟨mul_nonneg hi.1 (size_nonneg _),hi.2 (S i)⟩)
lemma tendsto_rk (f : ∀ i,X.rep i ⟶ Y.rep i):
  Tendsto (fun i => w i*rk (f i)) U.u (𝓝 (rk (U.arrow X Y f))):=by
 rw [← size_imageSubobject, ← cut_image]
 exact h.tendsto_size Y _
lemma tendsto_dirDist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => w i*dirDist (S i) (T i)) U.u
   (𝓝 (dirDist (U.cut X S) (U.cut X T))):=by
 refine U.tendsto_real (dirDist_nonneg ..) (U.tendsto_dirDist X S T) ?_
 filter_upwards [h] with i hi
 refine ⟨mul_nonneg hi.1 (dirDist_nonneg ..), ?_⟩
 rw [dirDist_eq_defect]
 exact hi.2 ((T i).grade (S i))
lemma tendsto_dist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => w i*dist (S i) (T i)) U.u
   (𝓝 (dist (U.cut X S) (U.cut X T))):=by
 simp_rw [dist_eq_dirDist_add,mul_add]
 exact (h.tendsto_dirDist X S T).add (h.tendsto_dirDist X T S)
end ScaledBy
variable {U} {u:Ultrafilter I}
lemma scaled_scaledBy {w:I → ℝ} (hw : ∀ᶠ i in u,0≤w i):
  (scaled C u w).ScaledBy w:=
 hw.mono fun i hi => ⟨hi,scaled_L C u w i⟩
lemma std_scaledBy:(std C u).ScaledBy (fun _ => 1):=
 Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul,std_L]⟩
section Scaled
variable {w:I → ℝ} (hw : ∀ᶠ i in u,0≤w i)
include hw
variable (X Y:(scaled C u w).UL)
end Scaled
section Std
lemma std_bounded_iff (A : ∀ i,C i):
  (std C u).Bounded A ↔ ∃ a:ℝ, ∀ᶠ i in u,len (A i)≤a:=
 (std C u).bounded_iff_real A _
  (Eventually.of_forall fun i => std_L C u i (A i))
lemma std_bounded {A : ∀ i,C i} {a:ℝ} (ha : ∀ᶠ i in u,len (A i)≤a):
  (std C u).Bounded A:=
 (std_bounded_iff _).mpr ⟨a,ha⟩
lemma std_bounded_of_tendsto {A : ∀ i,C i} {a:ℝ}
  (ha:Tendsto (fun i => len (A i)) u (𝓝 a)):(std C u).Bounded A:=
 std_bounded (ha.eventually (ge_mem_nhds (lt_add_one a)))
variable (X Y:(std C u).UL)
lemma std_tendsto_len:
  Tendsto (fun i => len (X.rep i)) u (𝓝 (len X)):=by
 simpa only [one_mul] using! std_scaledBy.tendsto_len X
lemma std_tendsto_size (S : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => size (S i)) u (𝓝 (size ((std C u).cut X S))):=by
 simpa only [one_mul] using! std_scaledBy.tendsto_size X S
lemma std_tendsto_rk (f : ∀ i,X.rep i ⟶ Y.rep i):
  Tendsto (fun i => rk (f i)) u (𝓝 (rk ((std C u).arrow X Y f))):=by
 simpa only [one_mul] using! std_scaledBy.tendsto_rk X Y f
lemma std_tendsto_dirDist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => dirDist (S i) (T i)) u
   (𝓝 (dirDist ((std C u).cut X S) ((std C u).cut X T))):=by
 simpa only [one_mul] using! std_scaledBy.tendsto_dirDist X S T
lemma std_tendsto_dist (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => dist (S i) (T i)) u
   (𝓝 (dist ((std C u).cut X S) ((std C u).cut X T))):=by
 simpa only [one_mul] using! std_scaledBy.tendsto_dist X S T
end Std
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable [∀ i,MonoidalCategory (C i)]
open Category MonoidalCategory Functor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
instance [∀ i,TensorRightExact (C i)]:TensorRightExact (∀ i,C i) where
 leftColim X:=inferInstanceAs (PreservesFiniteColimits (Functor.pi fun i => tensorLeft (X i)))
 rightColim X:=inferInstanceAs (PreservesFiniteColimits (Functor.pi fun i => tensorRight (X i)))
instance [∀ i,TensorExact (C i)]:TensorExact (∀ i,C i) where
 flat X:={
  leftLim:=inferInstanceAs (PreservesFiniteLimits (Functor.pi fun i => tensorLeft (X i)))
  rightLim:=inferInstanceAs (PreservesFiniteLimits (Functor.pi fun i => tensorRight (X i))) }
omit [∀ i,Abelian (C i)] in
instance {J:Type*} (r:J → I):(Pi.comap C r).Monoidal:=
 (inferInstance:(Functor.pi' fun j => Pi.eval C (r j)).Monoidal)
instance [∀ i,BraidedCategory (C i)] {J:Type*} (r:J → I):(Pi.comap C r).Braided:=
 (inferInstance:(Functor.pi' fun j => Pi.eval C (r j)).Braided)
class Multiplicative:Prop where
 unit:U.piLen (𝟙_ _)=1
 tensor : ∀ {X Y : ∀ i,C i},U.Bounded X → U.Bounded Y →
  U.piLen (X ⊗ Y)=U.piLen X*U.piLen Y
lemma multiplicative_of_eventually
  (hu : ∀ᶠ i in U.u,U.L i (𝟙_ _)=1)
  (ht : ∀ᶠ i in U.u, ∀ X Y,U.L i (X ⊗ Y)=U.L i X*U.L i Y):U.Multiplicative where
 unit:=tendsto_nhds_unique (U.tendsto_piLen _) (tendsto_const_nhds.congr' (hu.mono fun _ h => h.symm))
 tensor {X Y} hX hY:=tendsto_nhds_unique (U.tendsto_piLen _)
  ((ENNReal.Tendsto.mul (U.tendsto_piLen X) (.inr ((U.bounded_iff _).mp hY))
   (U.tendsto_piLen Y) (.inr ((U.bounded_iff _).mp hX))).congr'
   (ht.mono fun _ h => (h ..).symm))
instance [∀ i,Length (C i)] [∀ i,Length.Multiplicative (C i)] (u:Ultrafilter I):
  (std C u).Multiplicative:=
 multiplicative_of_eventually _
  (.of_forall fun i => by rw [std_L,len_unit,ENNReal.ofReal_one])
  (.of_forall fun i X Y => by rw [std_L,std_L,std_L,len_tensor,ENNReal.ofReal_mul (len_nonneg _)])
variable [U.Multiplicative]
lemma bounded_unit:U.Bounded (𝟙_ _):=
 (U.bounded_iff _).mpr (by rw [Multiplicative.unit]; exact ENNReal.one_ne_top)
lemma Bounded.tensor {U:Ultra C} [U.Multiplicative] {X Y} (hX:U.Bounded X) (hY:U.Bounded Y):
  U.Bounded (X ⊗ Y):=(U.bounded_iff _).mpr (by
 rw [Multiplicative.tensor hX hY]
 exact ENNReal.mul_ne_top ((U.bounded_iff _).mp hX) ((U.bounded_iff _).mp hY))
instance:U.Bounded.IsMonoidal where
 prop_unit:=U.bounded_unit
 prop_tensor _ _:=Bounded.tensor
lemma bddLen_unit:U.bddLen (𝟙_ _)=1:=by
 apply (ENNReal.ofReal_eq_ofReal_iff (U.bddLen.len_nonneg _) zero_le_one).mp
 rw [U.ofReal_bddLen,ENNReal.ofReal_one]
 exact Multiplicative.unit
lemma bddLen_tensor (X Y:U.Bdd):
  U.bddLen (X ⊗ Y)=U.bddLen X*U.bddLen Y:=by
 apply (ENNReal.ofReal_eq_ofReal_iff (U.bddLen.len_nonneg _)
  (mul_nonneg (U.bddLen.len_nonneg _) (U.bddLen.len_nonneg _))).mp
 simp only [ENNReal.ofReal_mul (U.bddLen.len_nonneg _),U.ofReal_bddLen]
 exact Multiplicative.tensor X.property Y.property
instance:U.bddLen.null.TensorIdeal where
 left X Y h:=by
  change U.bddLen Y=0 at h
  change U.bddLen (X ⊗ Y)=0
  rw [U.bddLen_tensor,h,mul_zero]
 right X Y h:=by
  change U.bddLen X=0 at h
  change U.bddLen (X ⊗ Y)=0
  rw [U.bddLen_tensor,h,zero_mul]
abbrev strictTensor:Localization.StrictTensor U.Q where
 bij:=U.Q_obj_bijective
 tensor X Y:=⟨X.rep ⊗ Y.rep,X.bounded.tensor Y.bounded⟩
 eqn _ _:=rfl
variable [∀ i,TensorExact (C i)]
instance:MonoidalCategory U.UL:=
 U.strictTensor.monoidalCategory U.bddLen.null.isoModSerre
instance:U.Q.Monoidal:=U.strictTensor.monoidal U.bddLen.null.isoModSerre
instance [∀ i,BraidedCategory (C i)]:BraidedCategory U.UL:=
 U.strictTensor.braidedCategory U.bddLen.null.isoModSerre
instance [∀ i,BraidedCategory (C i)]:U.Q.Braided:=
 U.strictTensor.braided U.bddLen.null.isoModSerre
instance [∀ i,SymmetricCategory (C i)]:SymmetricCategory U.UL:=
 U.strictTensor.symmetricCategory U.bddLen.null.isoModSerre
instance:TensorExact U.UL:=TensorExact.descend U.bddLen.null U.Q
instance:Length.Multiplicative U.UL where
 len_unit:=(U.len_Q (𝟙_ _)).trans U.bddLen_unit
 len_tensor X Y:=by
  change len (U.Q.obj (X.family ⊗ Y.family)) =
   len (U.Q.obj X.family)*len (U.Q.obj Y.family)
  rw [U.len_Q,U.len_Q,U.len_Q,U.bddLen_tensor]
@[simp] lemma rep_unit:(𝟙_ U.UL).rep=𝟙_ _:=rfl
@[simp] lemma rep_tensor (X Y:U.UL):(X ⊗ Y).rep=X.rep ⊗ Y.rep:=rfl
lemma ε_Q:ε U.Q=𝟙 _:=rfl
lemma μ_Q (X Y):μ U.Q X Y=𝟙 _:=rfl
lemma δ_Q (X Y):δ U.Q X Y=𝟙 _:=rfl
lemma Q_map_tensor {X Y Z T:U.Bdd} (f:X ⟶ Y) (g:Z ⟶ T):
  U.Q.map (f ⊗ₘ g)=U.Q.map f ⊗ₘ U.Q.map g:=by
 rw [map_tensor,U.μ_Q,U.δ_Q]
 erw [id_comp,comp_id]
lemma Q_map_braiding [∀ i,BraidedCategory (C i)] (X Y:U.Bdd):
  U.Q.map (β_ X Y).hom =
   (β_ (U.Q.obj X) (U.Q.obj Y)).hom:=by
 erw [map_braiding,δ_Q,μ_Q,id_comp,comp_id]
lemma arrow_tensor_arrow (X Y Z T:U.UL)
  (f : ∀ i,X.rep i ⟶ Y.rep i) (g : ∀ i,Z.rep i ⟶ T.rep i):
  U.arrow X Y f ⊗ₘ U.arrow Z T g =
   U.arrow (X ⊗ Z) (Y ⊗ T) (fun i => f i ⊗ₘ g i):=
 (U.Q_map_tensor (show X.family ⟶ Y.family from ⟨f⟩)
  (show Z.family ⟶ T.family from ⟨g⟩)).symm
lemma braiding_hom [∀ i,BraidedCategory (C i)] (X Y:U.UL):
  (β_ X Y).hom =
   U.arrow _ _ (fun i => (β_ (X.rep i) (Y.rep i)).hom):=
 (U.Q_map_braiding X.family Y.family).symm
variable {D:Type*} [Category* D] [MonoidalCategory D]
 (F:U.Bdd ⥤ D) (h:U.bddLen.null.isoModSerre.IsInvertedBy F)
section
variable [F.Monoidal]
abbrev descComparisons:(U.desc F h).Comparisons where
 unit:=εIso F
 tensor X Y:=μIso F X.family Y.family
instance:(U.desc F h).Monoidal:=
 (U.descComparisons F h).monoidal (Comparisons.lawful_of_localization _ U.Q F
  (U.descIso F h) U.bddLen.null.isoModSerre U.Q_obj_bijective.surjective
  (by erw [descIso_hom_app,U.ε_Q,(U.desc F h).map_id,comp_id,comp_id] <;> rfl)
  (by
   intro X Y
   erw [descIso_hom_app,descIso_hom_app,descIso_hom_app,U.μ_Q,(U.desc F h).map_id,
    comp_id,comp_id,id_tensorHom_id,id_comp]
   rfl))
lemma desc_ε:ε (U.desc F h)=ε F:=rfl
lemma desc_μ (X Y):μ (U.desc F h) X Y=μ F X.family Y.family:=rfl
instance:(U.descIso F h).hom.IsMonoidal where
 unit:=by erw [comp_ε,descIso_hom_app,comp_id,U.ε_Q,(U.desc F h).map_id,comp_id,desc_ε]
 tensor X Y:=by
  erw [comp_μ,descIso_hom_app,descIso_hom_app,descIso_hom_app,comp_id,
   id_tensorHom_id,id_comp,U.μ_Q,(U.desc F h).map_id,comp_id,desc_μ]
end
instance [∀ i,BraidedCategory (C i)] [BraidedCategory D] [F.Braided]:
  (U.desc F h).Braided where
 braided X Y:=by
  obtain ⟨X,rfl⟩:=U.Q_obj_bijective.surjective X
  obtain ⟨Y,rfl⟩:=U.Q_obj_bijective.surjective Y
  erw [← U.Q_map_braiding,U.desc_map]
  exact F.braidedLaw X Y
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable {A:Type*} [Category* A]
def Lands (F : ∀ i,A ⥤ C i):Prop:=
 ∀ X,U.Bounded (fun i => (F i).obj X)
variable (F : ∀ i,A ⥤ C i)
section Bounded
variable (h:U.Lands F)
abbrev intoBdd:A ⥤ U.Bdd where
 obj X:=⟨fun i => (F i).obj X,h X⟩
 map f:=⟨fun i => (F i).map f⟩
 map_id:=(U.Bounded.lift (Functor.pi' F) h).map_id
 map_comp:=(U.Bounded.lift (Functor.pi' F) h).map_comp
abbrev into:A ⥤ U.UL where
 obj X:=⟨fun i => (F i).obj X,h X⟩
 map f:=U.arrow _ _ fun i => (F i).map f
 map_id:=(U.intoBdd F h ⋙ U.Q).map_id
 map_comp:=(U.intoBdd F h ⋙ U.Q).map_comp
@[simp] lemma into_obj_rep (X):
  ((U.into F h).obj X).rep=fun i => (F i).obj X:=rfl
lemma into_map {X Y} (f:X ⟶ Y):
  (U.into F h).map f=U.arrow _ _ (fun i => (F i).map f):=rfl
lemma fmap_into {X} (S:Subobject X):
  S.fmap (U.into F h)=U.cut _ (fun i => S.fmap (F i)):=
 (U.cut_image ((U.into F h).obj S) ((U.into F h).obj X) (fun i => (F i).map S.arrow)).symm
instance [Preadditive A] [∀ i,(F i).Additive]:(U.intoBdd F h).Additive:=
 by
  constructor
  intro X Y f g
  apply U.Bounded.ι.map_injective
  change (Functor.pi' F).map (f+g)=(Functor.pi' F).map f+(Functor.pi' F).map g
  exact (Functor.pi' F).map_add
instance [∀ i,PreservesFiniteLimits (F i)]:PreservesFiniteLimits (U.intoBdd F h):=
 by
  have:PreservesFiniteLimits (U.intoBdd F h ⋙ U.Bounded.ι):=inferInstanceAs (PreservesFiniteLimits (Functor.pi' F))
  exact preservesFiniteLimits_of_reflects_of_preserves _ U.Bounded.ι
instance [∀ i,PreservesFiniteColimits (F i)]:PreservesFiniteColimits (U.intoBdd F h):=
 by
  have:PreservesFiniteColimits (U.intoBdd F h ⋙ U.Bounded.ι):=inferInstanceAs (PreservesFiniteColimits (Functor.pi' F))
  exact preservesFiniteColimits_of_reflects_of_preserves _ U.Bounded.ι
instance [Preadditive A] [∀ i,(F i).Additive]:(U.into F h).Additive:=
 inferInstanceAs ((U.intoBdd F h ⋙ U.Q).Additive)
instance [∀ i,PreservesFiniteLimits (F i)]:PreservesFiniteLimits (U.into F h):=
 comp_preservesFiniteLimits (U.intoBdd F h) U.Q
instance [∀ i,PreservesFiniteColimits (F i)]:PreservesFiniteColimits (U.into F h):=
 comp_preservesFiniteColimits (U.intoBdd F h) U.Q
variable {F} {G : ∀ i,A ⥤ C i} (k:U.Lands G)
def intoTrans (f : ∀ i,F i ⟶ G i):U.into F h ⟶ U.into G k where
 app X:=U.arrow _ _ (fun i => (f i).app X)
 naturality X Y g:=by
  rw [into_map,into_map,arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun i => (f i).naturality g)
lemma intoTrans_app (f : ∀ i,F i ⟶ G i) (X):
  (U.intoTrans h k f).app X=U.arrow _ _ (fun i => (f i).app X):=rfl
def intoIso (e : ∀ i,F i ≅ G i):U.into F h ≅ U.into G k where
 hom:=U.intoTrans h k (fun i => (e i).hom)
 inv:=U.intoTrans k h (fun i => (e i).inv)
 hom_inv_id:=by
  ext X
  rw [NatTrans.comp_app,intoTrans_app,intoTrans_app,arrow_comp_arrow,
   NatTrans.id_app, ← U.arrow_id]
  exact congrArg _ (funext fun i => ((e i).app X).hom_inv_id)
 inv_hom_id:=by
  ext X
  rw [NatTrans.comp_app,intoTrans_app,intoTrans_app,arrow_comp_arrow,
   NatTrans.id_app, ← U.arrow_id]
  exact congrArg _ (funext fun i => ((e i).app X).inv_hom_id)
end Bounded
section Raw
abbrev rawInto:A ⥤ U.Raw where
 obj X:=⟨fun i => (F i).obj X⟩
 map f:=U.rawArrow _ _ fun i => (F i).map f
 map_id:=(Functor.pi' F ⋙ U.rawQ).map_id
 map_comp:=(Functor.pi' F ⋙ U.rawQ).map_comp
@[simp] lemma rawInto_obj_rep (X):
  ((U.rawInto F).obj X).rep=fun i => (F i).obj X:=rfl
instance [Preadditive A] [∀ i,(F i).Additive]:(U.rawInto F).Additive:=
 inferInstanceAs ((Functor.pi' F ⋙ U.rawQ).Additive)
instance [∀ i,PreservesFiniteLimits (F i)]:PreservesFiniteLimits (U.rawInto F):=
 comp_preservesFiniteLimits (Functor.pi' F) U.rawQ
instance [∀ i,PreservesFiniteColimits (F i)]:PreservesFiniteColimits (U.rawInto F):=
 comp_preservesFiniteColimits (Functor.pi' F) U.rawQ
variable {F} {G : ∀ i,A ⥤ C i}
end Raw
section PreservesLength
variable [Abelian A] [Length A]
def Approaches:Prop:=
 ∀ X,Tendsto (fun i => U.L i ((F i).obj X)) U.u (𝓝 (ENNReal.ofReal (len X)))
variable {U F}
lemma Approaches.lands (h:U.Approaches F):U.Lands F:=
 fun X => .of_tendsto ENNReal.ofReal_ne_top (h X)
lemma Approaches.lenPres (h:U.Approaches F):(U.into F h.lands).LenPres:=by
 intro X
 apply (ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) (len_nonneg _)).mp
 exact tendsto_nhds_unique (U.tendsto_len _) (h X)
variable [∀ i,Length (C i)] {u:Ultrafilter I}
lemma std_approaches_of_tendsto
  (h : ∀ X,Tendsto (fun i => len ((F i).obj X)) u (𝓝 (len X))):
  (std C u).Approaches F:=
 fun X => ENNReal.tendsto_ofReal (h X)
lemma std_approaches (h : ∀ᶠ i in u,(F i).LenPres):(std C u).Approaches F:=
 std_approaches_of_tendsto fun X =>
  tendsto_const_nhds.congr' (h.mono fun _ hi => (hi X).symm)
lemma scaled_approaches {w:I → ℝ}
  (h : ∀ X,Tendsto (fun i => w i*len ((F i).obj X)) u (𝓝 (len X))):
  (scaled C u w).Approaches F:=by
 intro X
 exact (ENNReal.tendsto_ofReal (h X)).congr' (.of_forall fun i =>
  (scaled_L C u w i ((F i).obj X)).symm)
end PreservesLength
section Constant
variable (A) [Abelian A] [Length A] (u:Ultrafilter I)
abbrev const:Ultra (fun _:I => A):=std _ u
lemma const_approaches:(const A u).Approaches (fun _ => 𝟭 A):=
 std_approaches (.of_forall fun _ => .id)
abbrev diagonal:A ⥤ (const A u).UL:=
 (const A u).into (fun _ => 𝟭 A) (const_approaches A u).lands
variable {A} {X Y:A}
@[simp] lemma diagonal_obj_rep (X:A):
  ((diagonal A u).obj X).rep=fun _ => X:=rfl
end Constant
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable {J:Type*} {D:J → Type*} [∀ j,Category* (D j)] [∀ j,Abelian (D j)]
variable (V:Ultra D) (r:J → I) (F : ∀ j,C (r j) ⥤ D j)
def RespectsZero:Prop:=
 ∀ X,U.piLen X=0 → V.piLen (fun j => (F j).obj (X (r j)))=0
structure Respects:Prop where
 zero:U.RespectsZero V r F
 bounded (X):U.Bounded X → V.Bounded (fun j => (F j).obj (X (r j)))
def SameLength:Prop:=
 ∀ X,V.piLen (fun j => (F j).obj (X (r j)))=U.piLen X
section Criteria
variable {U V r F}
variable [∀ i,Length (C i)] [∀ j,Length (D j)]
  {u:Ultrafilter I} {v:Ultrafilter J}
end Criteria
noncomputable local instance projection1642L85p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1642L85p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
section
variable [∀ j,PreservesFiniteLimits (F j)] [∀ j,PreservesFiniteColimits (F j)]
section
variable (h:U.Respects V r F)
abbrev mapPre:U.Bdd ⥤ V.UL:=
 V.into (fun j => U.Bounded.ι ⋙ Pi.eval C (r j) ⋙ F j)
  (fun X => h.bounded X.obj X.property)
private lemma into_lim_general {A:Type*} [Category* A] (G : ∀ j,A ⥤ D j) (w:V.Lands G)
  [∀ j,PreservesFiniteLimits (G j)]:PreservesFiniteLimits (V.into G w):=by
 infer_instance
private lemma into_colim_general {A:Type*} [Category* A] (G : ∀ j,A ⥤ D j) (w:V.Lands G)
  [∀ j,PreservesFiniteColimits (G j)]:PreservesFiniteColimits (V.into G w):=by
 infer_instance
local instance:PreservesFiniteLimits (U.mapPre V r F h):=by
 let G : ∀ j,U.Bdd ⥤ D j:=fun j => U.Bounded.ι ⋙ Pi.eval C (r j) ⋙ F j
 haveI : ∀ j,PreservesFiniteLimits (G j):=by
  intro j
  exact comp_preservesFiniteLimits U.Bounded.ι (Pi.eval C (r j) ⋙ F j)
 exact into_lim_general V G (fun X => h.bounded X.obj X.property)
local instance:PreservesFiniteColimits (U.mapPre V r F h):=by
 let G : ∀ j,U.Bdd ⥤ D j:=fun j => U.Bounded.ι ⋙ Pi.eval C (r j) ⋙ F j
 haveI : ∀ j,PreservesFiniteColimits (G j):=by
  intro j
  exact comp_preservesFiniteColimits U.Bounded.ι (Pi.eval C (r j) ⋙ F j)
 exact into_colim_general V G (fun X => h.bounded X.obj X.property)
lemma mapPre_inverts:
  U.bddLen.null.isoModSerre.IsInvertedBy (U.mapPre V r F h):=by
 apply Serre.inverts_of_kills
 intro X hX
 change U.bddLen X=0 at hX
 rw [← len_eq_zero,
  ← ENNReal.ofReal_eq_ofReal_iff (len_nonneg _) le_rfl,V.ofReal_len,ENNReal.ofReal_zero]
 apply h.zero X.obj
 rw [← U.ofReal_bddLen,hX,ENNReal.ofReal_zero]
abbrev map:U.UL ⥤ V.UL where
 obj X:=⟨fun j => (F j).obj (X.rep (r j)),h.bounded _ X.bounded⟩
 map:=(U.desc _ (U.mapPre_inverts V r F h)).map
 map_id:=(U.desc _ (U.mapPre_inverts V r F h)).map_id
 map_comp:=(U.desc _ (U.mapPre_inverts V r F h)).map_comp
instance:PreservesFiniteLimits (U.map V r F h):=
 inferInstanceAs (PreservesFiniteLimits (U.desc _ (U.mapPre_inverts V r F h)))
instance:PreservesFiniteColimits (U.map V r F h):=
 inferInstanceAs (PreservesFiniteColimits (U.desc _ (U.mapPre_inverts V r F h)))
instance:(U.map V r F h).Additive:=
 (U.map V r F h).additive_of_preserves_binary_products
@[simp] lemma map_obj_rep (X:U.UL):
  ((U.map V r F h).obj X).rep=fun j => (F j).obj (X.rep (r j)):=rfl
lemma map_arrow (X Y:U.UL) (f):
  (U.map V r F h).map (U.arrow X Y f) =
  V.arrow _ _ (fun j => (F j).map (f (r j))):=
 U.desc_arrow _ (U.mapPre_inverts V r F h) X Y f
variable {U V r F}
variable {G : ∀ j,C (r j) ⥤ D j}
  [∀ j,PreservesFiniteLimits (G j)] [∀ j,PreservesFiniteColimits (G j)]
  (k:U.Respects V r G)
def mapTrans (f : ∀ j,F j ⟶ G j):U.map V r F h ⟶ U.map V r G k where
 app X:=V.arrow _ _ (fun j => (f j).app (X.rep (r j)))
 naturality _ _:=by
  refine U.naturality (U.map V r F h) (U.map V r G k)
   (fun X => V.arrow _ _ (fun j => (f j).app (X.rep (r j)))) ?_
  intro X Y g
  rw [map_arrow,map_arrow,arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun j => (f j).naturality _)
lemma mapTrans_app (f : ∀ j,F j ⟶ G j) (X):
  (mapTrans h k f).app X =
   V.arrow _ _ (fun j => (f j).app (X.rep (r j))):=rfl
end
section
variable (h:U.RespectsZero V r F)
include h in
lemma rawMapPre_inverts:
  U.piLen.null.isoModSerre.IsInvertedBy (V.rawInto (fun j => Pi.eval C (r j) ⋙ F j)):=by
 apply Serre.inverts_of_kills
 intro X hX
 change IsZero (V.rawQ.obj (fun j => (F j).obj (X (r j))))
 rw [← elen_eq_zero,elen_rawQ]
 exact h X hX
abbrev rawMap:U.Raw ⥤ V.Raw where
 obj X:=⟨fun j => (F j).obj (X.rep (r j))⟩
 map:=(U.rawDesc _ (U.rawMapPre_inverts V r F h)).map
 map_id:=(U.rawDesc _ (U.rawMapPre_inverts V r F h)).map_id
 map_comp:=(U.rawDesc _ (U.rawMapPre_inverts V r F h)).map_comp
instance:PreservesFiniteLimits (U.rawMap V r F h):=
 inferInstanceAs (PreservesFiniteLimits (U.rawDesc _ (U.rawMapPre_inverts V r F h)))
instance:PreservesFiniteColimits (U.rawMap V r F h):=
 inferInstanceAs (PreservesFiniteColimits (U.rawDesc _ (U.rawMapPre_inverts V r F h)))
instance:(U.rawMap V r F h).Additive:=
 (U.rawMap V r F h).additive_of_preserves_binary_products
@[simp] lemma rawMap_obj_rep (X:U.Raw):
  ((U.rawMap V r F h).obj X).rep=fun j => (F j).obj (X.rep (r j)):=rfl
variable {U V r F}
variable {G : ∀ j,C (r j) ⥤ D j}
  [∀ j,PreservesFiniteLimits (G j)] [∀ j,PreservesFiniteColimits (G j)]
  (k:U.RespectsZero V r G)
end
end
variable {U V r F} {K:Type*} {E:K → Type*} [∀ k,Category* (E k)]
  [∀ k,Abelian (E k)] {W:Ultra E} {s:K → J} {G : ∀ k,D (s k) ⥤ E k}
variable [∀ j,PreservesFiniteLimits (F j)] [∀ j,PreservesFiniteColimits (F j)]
  [∀ i,PreservesFiniteLimits (G i)] [∀ i,PreservesFiniteColimits (G i)]
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.Monoidal
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
open Category MonoidalCategory
open CategoryTheory.Functor CategoryTheory.Functor
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal CategoryTheory.Functor.Monoidal
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative] [∀ i,TensorExact (C i)]
section Into
variable {A:Type*} [Category* A] [MonoidalCategory A]
 (F : ∀ i,A ⥤ C i) (h:U.Lands F)
abbrev liftMon {A' B':Type*} [Category* A'] [Category* B']
  [MonoidalCategory A'] [MonoidalCategory B']
  (P:ObjectProperty B') [P.IsMonoidal] (G:A' ⥤ B') [G.Monoidal] (w : ∀ X,P (G.obj X)):
  (P.lift G w).Monoidal:=inferInstance
abbrev liftBraid {A' B':Type*} [Category* A'] [Category* B']
  [MonoidalCategory A'] [MonoidalCategory B'] [BraidedCategory A'] [BraidedCategory B']
  (P:ObjectProperty B') [P.IsMonoidal] (G:A' ⥤ B') [G.Braided] (w : ∀ X,P (G.obj X)):
  (P.lift G w).Braided:=inferInstance
instance [∀ i,(F i).Monoidal]:(U.intoBdd F h).Monoidal:=
 liftMon U.Bounded (Functor.pi' F) h
instance [BraidedCategory A] [∀ i,BraidedCategory (C i)] [∀ i,(F i).Braided]:
  (U.intoBdd F h).Braided:=
 liftBraid U.Bounded (Functor.pi' F) h
section
variable [∀ i,(F i).Monoidal]
abbrev intoComparisons:(U.into F h).Comparisons where
 unit:=U.iso _ _ (fun i => εIso (F i))
 tensor X Y:=U.iso _ _ (fun i => μIso (F i) X Y)
lemma intoComparisons_lawful:(U.intoComparisons F h).Lawful:=by
 change Comparisons.Lawful (F:=U.intoBdd F h ⋙ U.Q) _
 apply Comparisons.lawful_of_monoidal
 · erw [comp_ε,U.ε_Q,id_comp] <;> rfl
 · intro X Y
   erw [comp_μ,U.μ_Q,id_comp] <;> rfl
instance:(U.into F h).Monoidal:=
 (U.intoComparisons F h).monoidal (U.intoComparisons_lawful F h)
lemma into_ε:ε (U.into F h)=U.arrow _ _ (fun i => ε (F i)):=rfl
lemma into_μ (X Y):
  μ (U.into F h) X Y=U.arrow _ _ (fun i => μ (F i) X Y):=rfl
variable {U F} {G : ∀ i,A ⥤ C i} [∀ i,(G i).Monoidal] (k:U.Lands G)
instance (f : ∀ i,F i ⟶ G i) [∀ i,(f i).IsMonoidal]:
  (U.intoTrans h k f).IsMonoidal where
 unit:=by
  rw [into_ε,into_ε,intoTrans_app,arrow_comp_arrow]
  exact congrArg _ (funext fun i => NatTrans.IsMonoidal.unit (τ:=f i))
 tensor X Y:=by
  rw [into_μ,into_μ,intoTrans_app,intoTrans_app,intoTrans_app,arrow_tensor_arrow,
   arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun i => NatTrans.IsMonoidal.tensor (τ:=f i) X Y)
instance (f : ∀ i,F i ≅ G i) [∀ i,(f i).hom.IsMonoidal]:
  (U.intoIso h k f).hom.IsMonoidal:=
 inferInstanceAs (U.intoTrans h k (fun i => (f i).hom)).IsMonoidal
end
instance [BraidedCategory A] [∀ i,BraidedCategory (C i)] [∀ i,(F i).Braided]:
  (U.into F h).Braided where
 braided X Y:=by
  rw [into_μ,into_μ,into_map,braiding_hom,arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun i => (F i).braidedLaw X Y)
end Into
section Diagonal
variable {A:Type*} [Category* A] [Abelian A] [MonoidalCategory A] [TensorExact A]
 [Length A] [Length.Multiplicative A] (u:Ultrafilter I)
end Diagonal
section Map
variable {J:Type*} {D:J → Type*} [∀ j,Category* (D j)] [∀ j,Abelian (D j)]
 [∀ j,MonoidalCategory (D j)] [∀ j,TensorExact (D j)]
 (V:Ultra D) [V.Multiplicative] (r:J → I) (F : ∀ j,C (r j) ⥤ D j)
 [∀ j,PreservesFiniteLimits (F j)] [∀ j,PreservesFiniteColimits (F j)]
 (h:U.Respects V r F)
section
variable [∀ j,(F j).Monoidal]
abbrev mapComparisons:(U.map V r F h).Comparisons where
 unit:=V.iso _ _ (fun j => εIso (F j))
 tensor X Y:=V.iso _ _ (fun j => μIso (F j) (X.rep _) (Y.rep _))
abbrev genMon {A:Type*} [Category* A] [MonoidalCategory A]
  (G : ∀ j,A ⥤ D j) (w:V.Lands G) [∀ j,(G j).Monoidal]:(V.into G w).Monoidal:=
 inferInstance
local instance:(U.mapPre V r F h).Monoidal:=
 genMon V (fun j => U.Bounded.ι ⋙ Pi.eval C (r j) ⋙ F j) (fun X => h.bounded X.obj X.property)
lemma mapComparisons_lawful:(U.mapComparisons V r F h).Lawful:=by
 change Comparisons.Lawful (F:=U.desc _ (U.mapPre_inverts V r F h)) _
 apply Comparisons.lawful_of_monoidal
 · rw [desc_ε]
   unfold mapPre
   erw [into_ε]
   refine congrArg _ (funext fun j => ?_)
   erw [comp_ε,ObjectProperty.ι_ε,CategoryTheory.Functor.map_id,comp_id,comp_ε,
    show ε (Pi.eval C (r j))=𝟙 _ from rfl,(F j).map_id,comp_id]
   rfl
 · intro X Y
   rw [desc_μ]
   unfold mapPre
   erw [into_μ]
   refine congrArg _ (funext fun j => ?_)
   have e A B:μ (Pi.eval C (r j)) A B=𝟙 _:=rfl
   erw [comp_μ,ObjectProperty.ι_μ,CategoryTheory.Functor.map_id,comp_id,comp_μ,
    e,(F j).map_id,comp_id]
   rfl
instance:(U.map V r F h).Monoidal:=
 (U.mapComparisons V r F h).monoidal (U.mapComparisons_lawful V r F h)
lemma map_ε:ε (U.map V r F h)=V.arrow _ _ (fun j => ε (F j)):=rfl
lemma map_μ (X Y):μ (U.map V r F h) X Y =
  V.arrow _ _ (fun j => μ (F j) (X.rep _) (Y.rep _)):=rfl
variable {U V r F} {G : ∀ j,C (r j) ⥤ D j} [∀ j,(G j).Monoidal]
 [∀ j,PreservesFiniteLimits (G j)] [∀ j,PreservesFiniteColimits (G j)]
 (k:U.Respects V r G)
instance (f : ∀ j,F j ⟶ G j) [∀ j,(f j).IsMonoidal]:(mapTrans h k f).IsMonoidal where
 unit:=by
  rw [map_ε,map_ε,mapTrans_app,arrow_comp_arrow]
  exact congrArg _ (funext fun j => NatTrans.IsMonoidal.unit (τ:=f j))
 tensor X Y:=by
  rw [map_μ,map_μ,mapTrans_app,mapTrans_app,mapTrans_app,arrow_tensor_arrow,
   arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun j => NatTrans.IsMonoidal.tensor (τ:=f j) (X.rep _) (Y.rep _))
end
instance [∀ i,BraidedCategory (C i)] [∀ j,BraidedCategory (D j)] [∀ j,(F j).Braided]:
  (U.map V r F h).Braided where
 braided X Y:=by
  rw [map_μ,map_μ,U.braiding_hom,V.braiding_hom,map_arrow,
   arrow_comp_arrow,arrow_comp_arrow]
  exact congrArg _ (funext fun j => (F j).braidedLaw (X.rep _) (Y.rep _))
end Map
section Uniform
omit [U.Multiplicative] [∀ i,TensorExact (C i)] in
lemma uniformIsMonoidal
  (hu : ∀ i,U.L i (𝟙_ _)=1)
  (ht : ∀ i X Y,U.L i (X ⊗ Y)=U.L i X*U.L i Y):
  U.UniformlyBounded.IsMonoidal where
 prop_unit:=⟨1,ENNReal.one_ne_top,fun i => (hu i).le⟩
 prop_tensor X Y:=by
  rintro ⟨a,ha,hX⟩ ⟨b,hb,hY⟩
  exact ⟨a*b,ENNReal.mul_ne_top ha hb,
   fun i => (ht i (X i) (Y i)).le.trans (mul_le_mul' (hX i) (hY i))⟩
instance [∀ i,Length (C i)] [∀ i,Length.Multiplicative (C i)] (u:Ultrafilter I):
  (std C u).UniformlyBounded.IsMonoidal:=
 uniformIsMonoidal _ (fun i => by rw [std_L,len_unit,ENNReal.ofReal_one])
  (fun i X Y => by rw [std_L,std_L,std_L,len_tensor,ENNReal.ofReal_mul (len_nonneg _)])
variable [U.UniformlyBounded.IsMonoidal]
instance:U.uniformInclusion.Monoidal:=by
 unfold uniformInclusion
 infer_instance
instance [∀ i,BraidedCategory (C i)]:U.uniformInclusion.Braided:=by
 unfold uniformInclusion
 infer_instance
instance:U.uniformQ.Monoidal:=
 (inferInstance:(U.uniformInclusion ⋙ U.Q).Monoidal)
instance [∀ i,BraidedCategory (C i)]:U.uniformQ.Braided:=
 (inferInstance:(U.uniformInclusion ⋙ U.Q).Braided)
end Uniform
end CurveBSD.BSD.SharedCat.Ultra
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits Filter Topology Count
open scoped ENNReal
namespace CountCat.Proof
open BSD.SharedCat
variable {σ:Scale} {X Y:CountCat σ}
private lemma weight_iso (e:X ≅ Y):X.weight=Y.weight:=
 le_antisymm (weight_mono_retract _ _ e.hom_inv_id)
  (weight_mono_retract _ _ e.inv_hom_id)
private lemma split_mono (u:X ⟶ Y) [Mono u]:IsSplitMono u:=
 HasGInv.isSplitMono (split u)
private def rawLen (σ:Scale):Len (CountCat σ) ℝ where
 toFun X:=X.weight.toReal
 zero' h:=by rw [zero_weight.mp h,ENNReal.toReal_zero]
 nonneg' _:=ENNReal.toReal_nonneg
 iso' e:=by rw [weight_iso e]
 exact' {S} h:=by
  have:=h.mono_f
  have:=split_mono S.f
  let s:=ShortComplex.Splitting.ofExactOfRetraction S h.exact
   (retraction S.f) (by simp) h.epi_g
  let e:S.X₂ ≅ S.X₁.prod S.X₃:=
   s.isoBinaryBiproduct ≪≫ (biprod.uniqueUpToIso _ _ (prodBiconeIsBilimit ..)).symm
  rw [weight_iso e,weight_prod]
  exact ENNReal.toReal_add S.X₁.bounded S.X₃.bounded
private abbrev length (σ:Scale):Length (CountCat σ):=
 .ofLen (rawLen σ) (by
  intro X h
  exact zero_weight.mpr ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right X.bounded))
noncomputable local instance projection1935L54p1:BsdAux.TypeOf (@length) := @length
private lemma len_weight (X:CountCat σ):len X=X.weight.toReal:=rfl
private lemma rk_mass (u:X ⟶ Y):rk u=(mass u).toReal:=by
 obtain ⟨Z,a,b,rfl,_,_⟩:=factor u
 rw [rk_epi_comp,(rk_eq_len_source_iff _).mpr inferInstance,len_weight]
 congr 1
 apply le_antisymm
 · calc
    Z.weight=mass (section_ a ≫ (a ≫ b) ≫ retraction b):=by simp [mass_id]
    _≤_:=(mass_pre_le ..).trans (mass_post_le ..)
 · exact (mass_post_le ..).trans (mass_le_target _)
open scoped RankMetric
section Diagonal
private def eps (n:ℕ):ℝ:=(1/2)^n
private lemma eps_pos n:0<eps n:=by unfold eps; positivity
private lemma eps_lim:Tendsto eps atTop (𝓝 0):=
 tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
private lemma diagonal (σ:Scale) (P:ℕ → ℕ → Prop)
  (h : ∀ i, ∀ᶠ n in σ.f,P i n):
  ∃ d:ℕ → ℕ,Tendsto d σ.f atTop ∧ ∀ᶠ n in σ.f,P (d n) n:=by
 classical
 let d n:=Nat.findGreatest (fun i => P i n) (σ.k n)
 refine ⟨d,tendsto_atTop.2 (fun i => ?_),?_⟩
 · filter_upwards [σ.k_top.eventually (eventually_ge_atTop i),h i] with n hle hn
   exact Nat.le_findGreatest hle hn
 · filter_upwards [h 0] with n hn
   exact Nat.findGreatest_spec (P:=fun i => P i n) (Nat.zero_le _) hn
private def radius (σ:Scale) (n:ℕ) {A B:Type} (f:A → B):ℝ:=
 Real.log (Set.range f).ncard/σ.s n
private lemma edge {u v:X ⟶ Y} {f g} (hf:Rep u f) (hg:Rep v g):
  Tendsto (fun n => radius σ n (f n-g n)) σ.f (𝓝 (dist u v)):=by
 have he:=mass_rep (hf.sub hg)
 rw [dist_eq_rk,rk_mass,he]
 exact tendsto_rate_real (he.symm.trans_ne (charge_ne_top _))
private lemma hom_complete (X Y:CountCat σ):CompleteSpace (X ⟶ Y):=by
 apply Metric.complete_of_convergent_controlled_sequences eps eps_pos
 intro u hu
 choose f hf using fun i => exists_rep (u i)
 let P i n:=
  ‖radius σ n (defect (f i n))‖ < eps i ∧
   ∀ j∈Set.Iic i,radius σ n (f j n-f i n)<eps j
 have h (i) : ∀ᶠ n in σ.f,P i n:=by
  apply Eventually.and
  · have he:Count.cost σ (fun n => defect (f i n))=0:=(hf i).almostAdd
    have ht:Tendsto (fun n => radius σ n (defect (f i n))) σ.f (𝓝 0):=by
     rw [← ENNReal.toReal_zero, ← he]
     exact tendsto_rate_real (he.trans_ne ENNReal.zero_ne_top)
    exact ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact eps_pos i))
  · apply (eventually_all_finite (Set.finite_Iic i)).mpr
    exact fun j hj => (edge (hf j) (hf i)).eventually (gt_mem_nhds (hu _ _ _ le_rfl hj))
 obtain ⟨d,hd,hP⟩:=diagonal σ P h
 let g n:=f (d n) n
 have ha:AlmostAdd σ g:=by
  have ht:Tendsto (fun n => radius σ n (defect (g n))) σ.f (𝓝 0):=
   squeeze_zero_norm' (hP.mono fun _ hn => hn.1.le) (eps_lim.comp hd)
  exact (rate_of_tendsto ht).trans ENNReal.ofReal_zero
 obtain ⟨v,hv⟩:=almostAdd_iff.mp ha
 refine ⟨v,tendsto_iff_dist_tendsto_zero.mpr
  (squeeze_zero (fun _ => dist_nonneg) ?_ eps_lim)⟩
 intro i
 apply le_of_tendsto (edge (hf i) hv)
 filter_upwards [hP,hd.eventually (eventually_ge_atTop i)] with n hn hi
 exact (hn.2 i hi).le
end Diagonal
section Projectors
private lemma projector (S:Subobject X):
  ∃ p:X ⟶ X,p ≫ p=p∧imageSubobject p=S:=by
 have:=split_mono S.arrow
 refine ⟨retraction S.arrow ≫ S.arrow,by simp, ?_⟩
 rw [Subobject.image_comp,Subobject.image_eq_top_iff.mpr inferInstance,
  Subobject.push_top,Subobject.image_arrow]
private abbrev im (f:X ⟶ X):=imageSubobject f
private lemma complete (X:CountCat σ):CompleteSpace (Subobject X):=by
 apply Metric.complete_of_convergent_controlled_sequences eps eps_pos
 intro u hu
 choose q hq hqu using fun n => projector (u n)
 let p:ℕ → (X ⟶ X):=Nat.rec (q 0) (fun n p => adjustProj p (q (n+1)))
 have hp (n):p n ≫ p n=p n:=by
  cases n
  · exact hq _
  · exact adjustProj_idem _ (hq _)
 have hpu (n:ℕ):im (p n)=u n:=by
  cases n
  · exact hqu _
  · exact (image_adjustProj _ (hq _)).trans (hqu _)
 unfold im at hpu
 have hc:CauchySeq p:=by
  apply cauchySeq_of_le_geometric_two (C:=2)
  intro n
  rw [dist_eq_rk]
  apply (rk_sub_adjustProj (hp n) (hq (n+1))).trans
  rw [hpu,hqu]
  simpa [eps,div_pow] using (hu n n _ le_rfl (Nat.le_succ _)).le
 have:=hom_complete X X
 obtain ⟨r,hr⟩:=cauchySeq_tendsto_of_complete hc
 exact ⟨_,((RankMetric.continuous_imageSubobject.tendsto r).comp hr).congr hpu⟩
end Projectors
lemma length_laws (σ:Scale):
  ∃ _l:Length (CountCat σ),Length.Complete (CountCat σ) ∧
  ∀ X:CountCat σ,len X=X.weight.toReal:=
 ⟨length σ, .of_completeSpace complete,len_weight⟩
end CurveBSD.BSD.P2.CountCat.Proof
end
section
open CategoryTheory
namespace CurveBSD
open BSD.SharedCat CategoryTheory
namespace BSD.P2.CountCat
variable (σ:Count.Scale)
lemma length_laws:
  ∃ _l:Length (CountCat σ),Length.Complete (CountCat σ) ∧
  ∀ X:CountCat σ,len X=X.weight.toReal:=by
 exact Proof.length_laws σ
instance:Length (CountCat σ):=(length_laws σ).choose
instance:Length.Complete (CountCat σ):=(length_laws σ).choose_spec.1
lemma len_eq (X:CountCat σ):len X=X.weight.toReal:=
 (length_laws σ).choose_spec.2 X
end BSD.P2.CountCat
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Pencil
lemma fit_iff (P:Pencil):P.Fit ↔ P.IsGeom:=by
 exact Iff.rfl
lemma IsGeom.fit {P:Pencil} (h:P.IsGeom):P.Fit:=
 (fit_iff _).mpr h
lemma Fit.toGeom {P:Pencil} (h:P.Fit):P.IsGeom:=
 (fit_iff _).mp h
end CurveBSD.BSD.P2.Pencil
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable {σ:Scale} {c:Coords σ} {F:Level} {p:Pole} {I J:Index}
lemma cost_roomDecode (z):
  cost σ (roomDecode c F p I z)=cost σ z:=
 le_antisymm (cost_map_le σ z _) <|
  cost_le_of_fibers (Eventually.of_forall fun n _ _ h => roomLift_injective c F p n h)
variable (hp:p.Valid F)
include hp
private lemma codec_BXc94f480d7859 (c:Coords σ) (I:Index):
  Codec ((room c F p).test I) (roomDecode c F p I) (negligible σ I _)
   (BB σ F p) (roomRead c F p I) where
 carry:=(room_realization c hp I).carry
 ker z:=by
  change cost σ (roomDecode _ _ _ _ _)=0 ↔ _
  rw [cost_roomDecode, ← map_zero ((room c F p).test I),Reduced.mk_eq_mk,sub_zero]
 read {x} hx:=by
  have h:=(room_realization c hp I).cover hx
  exact ⟨h.choose,h.choose_spec,by rw [roomRead,dite_eq_left h]⟩
lemma roomDecode_bound (z):BB σ F p (roomDecode c F p I z):=
 (room_realization c hp I).bound z
variable {x y:Lists I c}
lemma roomRead_test (hx:BB σ F p x) (z):
  roomRead c F p I x=(room c F p).test I z ↔
   cost σ (x-roomDecode c F p I z)=0:=
 (codec_BXc94f480d7859 hp c I).read_test hx z
lemma roomRead_eq (hx:BB σ F p x) (hy:BB σ F p y):
  roomRead c F p I x=roomRead c F p I y ↔ cost σ (x-y)=0:=
 (codec_BXc94f480d7859 hp c I).read_eq hx hy
lemma roomRead_add (hx:BB σ F p x) (hy:BB σ F p y):
  roomRead c F p I (x+y)=roomRead c F p I x+roomRead c F p I y:=
 (codec_BXc94f480d7859 hp c I).read_add hx hy (hx.add hy)
lemma roomRead_zero:roomRead c F p I 0=0:=by
 simpa using roomRead_add (c:=c) (I:=I) hp BB.zero BB.zero
lemma roomRead_sub (hx:BB σ F p x) (hy:BB σ F p y):
  roomRead c F p I (x-y)=roomRead c F p I x-roomRead c F p I y:=by
 rw [eq_sub_iff_add_eq, ← roomRead_add hp (hx.sub hy) hy,sub_add_cancel]
lemma roomRead_decode (z):
  roomRead c F p I (roomDecode c F p I z)=(room c F p).test I z:=by
 rw [roomRead_test hp (roomDecode_bound hp z),sub_self,cost_zero]
lemma roomRead_surj (u:(room c F p).Test I):
  ∃ x,BB σ F p x∧roomRead c F p I x=u:=by
 obtain ⟨z,rfl⟩:=Reduced.mk_surj u
 exact ⟨_,roomDecode_bound hp z,roomRead_decode hp z⟩
lemma charge_roomRead (hx:BB σ F p x):
  Reduced.charge (roomRead c F p I x)=cost σ x:=by
 obtain ⟨z,hz⟩:=Reduced.mk_surj (roomRead c F p I x)
 rw [← hz,Reduced.charge_mk, ← cost_roomDecode]
 exact (cost_eq_of_sub ((roomRead_test hp hx z).mp hz.symm)).symm
lemma reindex_roomRead (hx:BB σ F p x) (f : ∀ n,J n → I n):
  Reduced.reindex (J:=J) f (roomRead c F p I x) =
   roomRead c F p J (fun n j => x n (f n j)):=by
 obtain ⟨z,hz⟩:=Reduced.mk_surj (roomRead c F p I x)
 rw [← hz]
 symm
 apply (roomRead_test hp (hx.reindex f) (fun n j => z n (f n j))).mpr
 exact le_antisymm ((cost_reindex_le σ (x-roomDecode c F p I z) f).trans
  ((roomRead_test hp hx z).mp hz.symm).le) zero_le
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
universe v u w
namespace BSD.H2.Pred
variable {L:Type u} [Category.{v} L] [Preadditive L]
 {X:L → Type w} [∀ A,PartialOrder (X A)] [∀ A,BoundedOrder (X A)]
 {P:Pred X}
structure Piece (hb:P.Bounded) where
 A:L
 x:X A
namespace Piece
variable {hb:P.Bounded} {S T U:Piece hb}
def carriers (S T:Piece hb):AddSubgroup (S.A ⟶ T.A) :=
 { carrier:={f | P.carry S.x f T.x}
 , zero_mem':=P.zero ..
 , add_mem':=P.add
 , neg_mem':=P.neg }
def trivial (S T:Piece hb):AddSubgroup (carriers S T) :=
 { carrier:={f | P.carry S.x f.val ⊥}
 , zero_mem':=P.zero ..
 , add_mem':=P.add
 , neg_mem':=P.neg }
abbrev Hom (S T:Piece hb):=(carriers S T) ⧸ (trivial S T)
open Preadditive
def comp:Hom S T → Hom T U → Hom S U:=
 Quotient.lift₂
  (fun f g => QuotientAddGroup.mk ⟨f.val ≫ g.val,P.comp f.property g.property⟩)
  (by
   intro f g f' g' hf hg
   have hf':P.carry S.x (f.val-f'.val) ⊥:=
    (QuotientAddGroup.eq_iff_sub_mem (N:=trivial S T)).mp (Quotient.sound hf)
   have hg':P.carry T.x (g.val-g'.val) ⊥:=
    (QuotientAddGroup.eq_iff_sub_mem (N:=trivial T U)).mp (Quotient.sound hg)
   apply QuotientAddGroup.eq_iff_sub_mem.mpr
   change P.carry S.x (f.val ≫ g.val-f'.val ≫ g'.val) ⊥
   rw [← sub_add_sub_cancel (f.val ≫ g.val) (f'.val ≫ g.val), ← sub_comp, ← comp_sub]
   exact P.add (P.comp hf' (hb.bot ..)) (P.comp f'.property hg'))
instance:CategoryStruct (Piece hb) where
 Hom:=Hom
 id _:=QuotientAddGroup.mk ⟨𝟙 _,P.id _⟩
 comp:=comp
def hom (S T:Piece hb) (f:S.A ⟶ T.A) (hf:P.carry S.x f T.x):S ⟶ T:=
 QuotientAddGroup.mk ⟨f,hf⟩
lemma hom_surj (a:S ⟶ T) : ∃ f hf,S.hom T f hf=a:=by
 obtain ⟨⟨f,hf⟩,h⟩:=QuotientAddGroup.mk'_surjective (trivial S T) a
 exact ⟨f,hf,h⟩
lemma hom_id (S:Piece hb):S.hom S (𝟙 _) (P.id _)=𝟙 S:=rfl
lemma comp_hom {f g hf hg}:
  S.hom T f hf ≫ T.hom U g hg=S.hom U (f ≫ g) (P.comp hf hg):=rfl
lemma hom_eq {f g hf hg}:
  S.hom T f hf=S.hom T g hg ↔ P.carry S.x (f-g) ⊥:=
 QuotientAddGroup.eq_iff_sub_mem
lemma hom_congr {f g hf hg} (h:f=g):S.hom T f hf=S.hom T g hg:=by cases h; rfl
instance:Category (Piece hb) where
 id_comp a:=by
  obtain ⟨_,_,rfl⟩:=hom_surj a
  rw [← hom_id,comp_hom]
  exact hom_congr (Category.id_comp _)
 comp_id a:=by
  obtain ⟨_,_,rfl⟩:=hom_surj a
  rw [← hom_id,comp_hom]
  exact hom_congr (Category.comp_id _)
 assoc a b c:=by
  obtain ⟨_,_,rfl⟩:=hom_surj a
  obtain ⟨_,_,rfl⟩:=hom_surj b
  obtain ⟨_,_,rfl⟩:=hom_surj c
  simp only [comp_hom]
  exact hom_congr (Category.assoc ..)
instance:AddCommGroup (S ⟶ T):=inferInstanceAs (AddCommGroup (Hom S T))
lemma hom_zero (S T:Piece hb):S.hom T 0 (P.zero ..)=0:=rfl
lemma add_hom {f g hf hg}:
  S.hom T f hf+S.hom T g hg=S.hom T (f+g) (P.add hf hg):=rfl
instance:Preadditive (Piece hb) :=
 { add_comp _ _ _ a b c:=by
    obtain ⟨_,_,rfl⟩:=hom_surj a
    obtain ⟨_,_,rfl⟩:=hom_surj b
    obtain ⟨_,_,rfl⟩:=hom_surj c
    simp only [comp_hom,add_hom]
    exact hom_congr (add_comp ..)
 , comp_add _ _ _ a b c:=by
    obtain ⟨_,_,rfl⟩:=hom_surj a
    obtain ⟨_,_,rfl⟩:=hom_surj b
    obtain ⟨_,_,rfl⟩:=hom_surj c
    simp only [comp_hom,add_hom]
    exact hom_congr (comp_add ..) }
lemma hom_eq_zero {f hf}:
  S.hom T f hf=0 ↔ P.carry S.x f ⊥:=by
 rw [← hom_zero,hom_eq,sub_zero]
abbrev of (hb:P.Bounded) {A:L} (x:X A):Piece hb:=⟨A,x⟩
lemma isZero_bot (hb:P.Bounded) (A:L):IsZero (of hb (⊥:X A)):=by
 rw [IsZero.iff_id_eq_zero, ← hom_id,hom_eq_zero]
 exact P.id _
instance [Nonempty L]:HasZeroObject (Piece hb):=
 ⟨_,isZero_bot hb (Classical.arbitrary L)⟩
variable {A:L} {x y:X A}
def incl (hb:P.Bounded) (h:x≤y):of hb x ⟶ of hb y:=
 hom _ _ (𝟙 _) (P.carry_id.mpr h)
instance (h:x≤y):Mono (incl hb h) where
 right_cancellation a b hab:=by
  obtain ⟨_,_,rfl⟩:=hom_surj a
  obtain ⟨_,_,rfl⟩:=hom_surj b
  simp only [incl,comp_hom,hom_eq,Category.comp_id] at hab ⊢
  exact hab
def whole (hb:P.Bounded):L ⥤ Piece hb where
 obj A:=of hb (⊤:X A)
 map f:=hom _ _ f (hb.top ..)
 map_id _:=rfl
 map_comp _ _:=rfl
instance:(whole hb).Additive where
 map_add:=by intros; rfl
def ι (S:Piece hb):S ⟶ (whole hb).obj S.A:=
 incl hb (show S.x≤⊤ from le_top)
lemma hom_ι {f hf}:
  S.hom T f hf ≫ T.ι=S.ι ≫ (whole hb).map f:=by
 simp only [ι,incl,whole]
 rw [comp_hom,comp_hom]
 exact hom_congr (by simp)
instance (S:Piece hb):Mono S.ι:=inferInstanceAs (Mono (incl hb (show S.x≤⊤ from le_top)))
def frame {s:SumFrame S.A T.A U.A} (h:P.Split s S.x T.x U.x):
  SumFrame S T U where
 fst:=hom _ _ _ h.fst
 snd:=hom _ _ _ h.snd
 inl:=hom _ _ _ h.inl
 inr:=hom _ _ _ h.inr
 inl_fst:=by rw [comp_hom, ← hom_id]; exact hom_congr s.inl_fst
 inl_snd:=by rw [comp_hom, ← hom_zero]; exact hom_congr s.inl_snd
 inr_fst:=by rw [comp_hom, ← hom_zero]; exact hom_congr s.inr_fst
 inr_snd:=by rw [comp_hom, ← hom_id]; exact hom_congr s.inr_snd
 total:=by rw [comp_hom,comp_hom,add_hom, ← hom_id]; exact hom_congr s.total
lemma hasBinaryBiproducts (hs:P.Sums):HasBinaryBiproducts (Piece hb):=by
 constructor
 intro S T
 obtain ⟨_,_,z,h⟩:=hs S.x T.x
 exact (frame (S:=S) (T:=T) (U:=of hb z) h).bin.hasBinaryBiproduct
lemma hasFiniteBiproducts [Nonempty L] (hs:P.Sums):
  HasFiniteBiproducts (Piece hb):=
 have:=hasBinaryBiproducts (hb:=hb) hs
 have:HasFiniteProducts (Piece hb):=hasFiniteProducts_of_has_binary_and_terminal
 .of_hasFiniteProducts
section
variable {f:S.A ⟶ T.A} {hf:P.carry S.x f T.x} {k:X S.A} {i:X T.A}
lemma kernel_w (h:P.Sorts S.x f ⊥ k i):
  incl hb (h.le_ker.mp le_rfl).1 ≫ S.hom T f hf=0:=by
 rw [incl,comp_hom,hom_eq_zero]
 simpa using (h.le_ker.mp le_rfl).2
def isKernel (h:P.Sorts S.x f ⊥ k i):
  IsLimit (KernelFork.ofι _ (kernel_w (hf:=hf) h)):=
 KernelFork.IsLimit.ofι' _ _ fun a ha => Nonempty.some (by
  obtain ⟨g,hg,rfl⟩:=hom_surj a
  rw [comp_hom,hom_eq_zero] at ha
  refine ⟨hom _ _ g (h.ker.mpr ⟨hg,ha⟩), ?_⟩
  rw [incl,comp_hom]
  exact hom_congr (Category.comp_id _))
end
end Piece
open Piece
namespace Ranked
variable {l : ∀ {A},X A → ℝ} (hr:P.Ranked l) {hb:P.Bounded}
include hr
lemma hasKernels:HasKernels (Piece hb) where
 has_limit {S T} a:=by
  obtain ⟨f,hf,rfl⟩:=hom_surj a
  obtain ⟨_,_,h,_⟩:=hr.sorts S.x f ⊥
  exact ⟨_,isKernel h⟩
lemma hasFiniteLimits [Nonempty L] (hs:P.Sums):HasFiniteLimits (Piece hb):=
 have:=Piece.hasFiniteBiproducts (hb:=hb) hs
 have:=hr.hasKernels (hb:=hb)
 have:HasEqualizers (Piece hb):=Preadditive.hasEqualizers_of_hasKernels
 hasFiniteLimits_of_hasEqualizers_and_finite_products
lemma le_of_mono {S T:Piece hb} (a:S ⟶ T) [Mono a]:l S.x≤l T.x:=by
 obtain ⟨f,hf,rfl⟩:=hom_surj a
 obtain ⟨k,i,h,hl⟩:=hr.sorts S.x f ⊥
 have hk:=kernel_w (hf:=hf) h
 rw [← zero_comp (f:=S.hom T f hf),cancel_mono,incl,hom_eq_zero,P.carry_id] at hk
 rw [show k=⊥ from le_bot_iff.mp hk,hr.len_bot,hr.len_bot,zero_add,add_zero] at hl
 exact hl.ge.trans (hr.strictMono.monotone ((h.push hb).le_iff.mpr hf))
lemma iso {S T:Piece hb} (e:S ≅ T):l S.x=l T.x:=
 le_antisymm (hr.le_of_mono e.hom) (hr.le_of_mono e.inv)
lemma rank_nullity [HasKernels (Piece hb)]
  {S T:Piece hb} {f:S.A ⟶ T.A} {i:X T.A}
  (hf:P.carry S.x f T.x) (hi:P.Push S.x f i):
  l S.x=l (kernel (S.hom T f hf)).x+l i:=by
 obtain ⟨k,_,h,hl⟩:=hr.sorts S.x f ⊥
 have e:kernel (S.hom T f hf) ≅ of hb k:=
  (kernelIsKernel _).conePointUniqueUpToIso (isKernel h)
 rw [hr.iso e,hi.unique (h.push hb)]
 rw [hr.len_bot,add_zero] at hl
 exact hl.symm
lemma kernel_bound [HasKernels (Piece hb)]
  {S T:Piece hb} (a:S ⟶ T):0≤l T.x-(l S.x-l (kernel a).x):=by
 obtain ⟨f,hf,rfl⟩:=hom_surj a
 obtain ⟨_,_,h,_⟩:=hr.sorts S.x f ⊥
 rw [hr.rank_nullity hf (h.push hb),add_sub_cancel_left,sub_nonneg]
 exact hr.strictMono.monotone ((h.push hb).le_iff.mpr hf)
lemma split_epi [HasKernels (Piece hb)]
  {S T:Piece hb} {a:S ⟶ T} {b:T ⟶ S} (h:b ≫ a=𝟙 _):
  l S.x=l (kernel a).x+l T.x:=by
 obtain ⟨f,hf,rfl⟩:=hom_surj a
 obtain ⟨g,hg,rfl⟩:=hom_surj b
 obtain ⟨_,i,hi,_⟩:=hr.sorts S.x f ⊥
 have hi:=hi.push hb
 have:i=T.x:=by
  refine le_antisymm (hi.le_iff.mpr hf) (P.carry_id.mp ?_)
  rw [comp_hom, ← Piece.hom_id,hom_eq] at h
  simpa using P.sub (P.comp hg hi.carry) (P.right h bot_le)
 subst i
 exact hr.rank_nullity hf hi
lemma add (S T:Piece hb) [HasBinaryBiproduct S T]:
  l (S ⊞ T).x=l S.x+l T.x:=by
 have:=hr.hasKernels (hb:=hb)
 have e:kernel (biprod.snd:S ⊞ T ⟶ T) ≅ S:=
  (kernelIsKernel _).conePointUniqueUpToIso (biprod.isKernelSndKernelFork S T)
 rw [hr.split_epi (S:=S ⊞ T) biprod.inr_snd,hr.iso e]
end Ranked
end BSD.H2.Pred
end CurveBSD
end
end
