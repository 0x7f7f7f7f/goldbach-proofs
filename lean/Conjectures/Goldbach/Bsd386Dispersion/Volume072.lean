import Conjectures.Goldbach.Bsd386Dispersion.Volume067
import Conjectures.Goldbach.Bsd386Dispersion.Volume068
import Mathlib.Analysis.Convex.Integral
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1
universe u
namespace Interpolation
open Filter Real
variable {a B:ℝ} {E:Set ℝ} {m:ℝ → ℕ} {J:Type u}
namespace Iteration
private def cost (S:ℕ → ℝ):ℕ → ℝ
 | 0 => 2
 | j+1 => 1+S (j+1)*cost S j
variable {S:ℕ → ℝ}
private lemma cost_pos (hS : ∀ j,0<S j) (j:ℕ):0<cost S j:=by
 induction j with
 | zero => exact zero_lt_two
 | succ j ih => exact add_pos zero_lt_one (mul_pos (hS _) ih)
private lemma total (hS : ∀ j,0<S j) (hs:S 0≤1/2)
  (u:ℕ → ℕ → ℝ) (hu : ∀ j,0≤u j 0) (hm:Monotone (fun j => u j 0))
  (h : ∀ j i,u j (i+1)≤S j*u (j-1) i) (n j:ℕ):
  ∑ i∈Finset.range n,u j i≤cost S j*u j 0:=by
 induction n generalizing j with
 | zero =>
   rw [Finset.range_zero,Finset.sum_empty]
   exact mul_nonneg (cost_pos hS j).le (hu _)
 | succ n ih =>
   rw [Finset.sum_range_succ']
   calc
    _≤(∑ i∈Finset.range n,S j*u (j-1) i)+u j 0:= add_le_add (Finset.sum_le_sum (fun _ _ => h ..)) le_rfl

    _≤S j*(cost S (j-1)*u j 0)+u j 0:=by
     rw [← Finset.mul_sum]
     exact add_le_add (mul_le_mul_of_nonneg_left ((ih _).trans
      (mul_le_mul_of_nonneg_left (hm (Nat.sub_le _ _)) (cost_pos hS _).le)) (hS _).le) le_rfl
    _=(1+S j*cost S (j-1))*u j 0:=by ring
    _≤_:=by
     apply mul_le_mul_of_nonneg_right _ (hu j)
     cases j with
     | zero => simp [cost]; linarith
     | succ j => exact le_rfl
variable {R:ℕ → ℝ} {k:ℕ} {f:J → ℝ → ℝ}
private lemma run (ha:0<a) (hB:a≤B) (hR : ∀ j,0<R j) (hS : ∀ j,0<S j)
  (hs:S 0≤1/2)
  {p u:(J → ℝ → ℝ) → J → ℝ → ℝ}
  (h : ∀ g,HasDecay a g → Step a B E m k R S g (p g) (u g))
  (hf:HasDecay a f):
  ∃ P,Kept B E P∧JetMatch m P f∧(∀ i j,f i=f j → P i=P j) ∧
   ∀ j,decayNorm B j P≤R j*(cost S (j+k)*decayNorm a (j+k) f):=by
 let F:ℕ → J → ℝ → ℝ:=Nat.rec f fun _ => u
 let P n:=p (F n)
 have hF (n):HasDecay a (F n):=by
  induction n with
  | zero => exact hf
  | succ n ih => exact (h _ ih).decay
 have hstep n:Step a B E m k R S (F n) (P n) (F (n+1)):=h _ (hF n)
 have hcost:=total hS hs (fun j i => decayNorm a j (F i))
  (fun _ => decayNorm_nonneg ..) hf.monotone_norm (fun j i => (hstep i).discard j)
 have hsum (j):Summable (fun i => decayNorm a j (F i)):=
  summable_of_sum_range_le (fun _ => decayNorm_nonneg ..) (fun n => hcost n j)
 have hlim:DecayLimit a F atTop 0:=
  .zero hF (fun j => (hsum j).tendsto_atTop_zero)
 have hp:DecaySeries B P:=
  ⟨ha.le.trans hB,fun i => (hstep i).kept.decay,fun j =>
   ((hsum (j+k)).mul_left (R j)).of_nonneg_of_le
    (fun _ => decayNorm_nonneg ..) (fun i => (hstep i).keep j)⟩
 have hl (i j) (he:f i=f j):(∑' n,P n) i=(∑' n,P n) j:=by
  have hs (n):F n i=F n j:=by
   induction n with
   | zero => exact he
   | succ n ih => exact ((hstep n).label ih).2
  funext x
  rw [hp.eval,hp.eval]
  exact tsum_congr fun n => congrFun ((hstep n).label (hs n)).1 x
 refine ⟨∑' i,P i,Kept.series (fun i => (hstep i).kept) hp, ?_,hl,fun j => ?_⟩
 · have hP:=hp.seq.mono hB
   rw [← add_zero (∑' i,P i)]
   refine JetMatch.limit ha (hP.add hlim) (.const hf) ?_
   intro n
   induction n with
   | zero =>
     rw [Finset.sum_range_zero,zero_add]
     exact .refl
   | succ n ih =>
     rw [Finset.sum_range_succ,add_assoc]
     exact (JetMatch.refl.add (hstep n).jets ha (hP.term n) (hP.term n)
      (((hp.term n).mono hB).add (hF (n+1))) (hF n)).trans ih
 · refine (hp.norm j).trans (((hp.summable_norm j).tsum_le_tsum
    (fun i => (hstep i).keep j) ((hsum (j+k)).mul_left _)).trans ?_)
   rw [tsum_mul_left]
   exact mul_le_mul_of_nonneg_left ((hsum _).tsum_le_of_sum_range_le
    (fun n => hcost n (j+k))) (hR j).le
end Iteration
structure Interpolant (B:ℝ) (E:Set ℝ) (m:ℝ → ℕ) (f P:J → ℝ → ℝ):Prop where
 decay:HasDecay B P
 nonneg:0≤P
 zero (j) (x):x∉E → P j x=0
 jets:JetMatch m P f
variable {f P:J → ℝ → ℝ}
lemma padding {C D:ℝ} (ha:0<a) (hB:a≤B)
  (hC:0<C) (hD:0<D):
  ∃ (k:ℕ) (H:ℝ) (M:ℕ → ℝ),0<H∧(∀ j,0<M j) ∧
   ∀ {m:ℝ → ℕ} {δ:ℝ},(∀ y,m (-y)=m y) → LogSparse m D → ZeroGap m δ →
   ∀ {E:Set ℝ} {T:ℝ},Room E T C →
   ∀ {J:Type u} {f:J → ℝ → ℝ},HasDecay a f →
    ∃ P,Interpolant B E m f P∧(∀ i j,f i=f j → P i=P j) ∧
     ∀ j,decayNorm B j (shift (-T) P) ≤
      M j*exp (H/δ)*exp (a*|T|)*decayNorm a (j+k) f:=by
 obtain ⟨k,H,R,S,hH,hR,hS,hS₀,h⟩:=Step.contracting.{u} ha hB hC hD
 refine ⟨k,H,(fun j => R j*Iteration.cost S (j+k)),hH,
  (fun j => mul_pos (hR j) (Iteration.cost_pos hS _)), ?_⟩
 intro m δ hs hm hg E T he J f hf
 have he':=he.shift T
 rw [sub_self] at he'
 obtain ⟨p,u,hstep⟩:=h hs hm hg he' J
 obtain ⟨P,hP,hj,hlabel,hc⟩:=Iteration.run ha hB
  (fun j => mul_pos (hR j) (exp_pos (H/δ))) hS hS₀ hstep (hf.shift (-T))
 have hi:Interpolant B E m f (shift T P):=by
  refine ⟨hP.decay.shift T,fun j x => hP.nonneg j (x-T),
   fun j x hx => hP.zero j (x-T) (by simpa), ?_⟩
  have hv:=hj.shift ha (hP.decay.mono hB) (hf.shift (-T)) T
  change JetMatch m _ (shift T (shift (-T) f)) at hv
  rwa [show shift T (shift (-T) f)=f by ext; simp [shift]] at hv
 refine ⟨_,hi,fun i j hij => funext fun x =>
  congrFun (hlabel i j (funext fun y => congrFun hij (y - -T))) (x-T),fun j => ?_⟩
 rw [show shift (-T) (shift T P)=P by ext; simp [shift]]
 refine (hc j).trans ?_
 have hshift:=hf.norm_shift (-T) (j+k)
 rw [abs_of_pos ha,abs_neg] at hshift
 exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift
  (Iteration.cost_pos hS _).le) (mul_nonneg (hR j).le (exp_pos _).le)).trans_eq (by ring)
end Interpolation
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P2.Rx
variable (P Q:Rx)
def contact:ℝ:=P.mu*Q.nu+P.nu*Q.mu-P.seam.cross Q.seam
def predLen (a b:ℝ):ℝ:=(a-P.mu)*(b-P.nu)-P.seam.energy
def B (D:Pole×Pole):ℝ:=P.predLen D.1.width D.2.width
def Wide (D:Pole×Pole):Prop:=P.mu<D.1.width∧P.nu<D.2.width
end CurveBSD.BSD.P2.Rx
section
open Filter
namespace CurveBSD.BSD.P1
open Common Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius NNReal
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
def Radial (Z:ℝ → Gal(K/ℚ) → DivArray K) (a:DivIndex K → ℂ):Prop:=
 ∀ t g i,Z t g i =
  (Complex.exp (Complex.I*i.2*t)*(i.weight*a i))•i.1.matrix (g⁻¹)
namespace Radial
omit [IsGalois ℚ K] in
private local instance:CompleteSpace (DivArray K):=
 inferInstanceAs (CompleteSpace (DivArray.Model K))
variable (Z:ℝ → Gal(K/ℚ) → DivArray K) {a:DivIndex K → ℂ}
 (j:DivIndex K)
private def step (t:ℝ):DivArray K:=
 (Nat.card Gal(K/ℚ):ℂ)⁻¹ • ∑ g,demod j.1 j.2 t g•Z t g
private def avg (T:ℝ):=T⁻¹ • ∫ t in (0:ℝ)..T,step Z j t
variable {Z}
variable (c : ∀ g,Continuous (fun t => Z t g))
omit [IsGalois ℚ K] in
include c in
private lemma cont:Continuous (step Z j):=by
 unfold step demod; fun_prop
private def shot (a:DivIndex K → ℂ) (i:DivIndex K):i.1.Mat:=
 ((i.weight*a i)/i.1.d:ℂ)•1
open scoped Classical in
private lemma step_apply (h:Radial Z a) (i:DivIndex K) (t:ℝ):
  step Z j t i =
   Complex.exp (Complex.I*(i.2-j.2:ℝ)*t) •
    if i.1=j.1 then shot a i else 0:=by
 have hs:(if i.1=j.1 then shot a i else 0) =
   (i.weight*a i:ℂ)•i.1.fourier j.1.char:=by
  rw [Irr.fourier_char]
  split
  · simp [shot,smul_smul,div_eq_mul_inv]
  · simp
 rw [step,DivArray.csmul_apply,DivArray.sum_apply,hs,Irr.fourier_apply,
  smul_smul,smul_comm _ (Nat.card Gal(K/ℚ):ℂ)⁻¹]
 congr 1
 rw [Finset.smul_sum]
 refine Finset.sum_congr rfl fun g _ => ?_
 rw [DivArray.csmul_apply,h,smul_smul,smul_smul,demod]
 rw [show Complex.I * ↑(i.2-j.2)*t =
  -Complex.I*j.2*t+Complex.I*i.2*t by push_cast; ring,Complex.exp_add]
 congr 1
 ring
open scoped Classical in
include c in
private lemma avg_apply (h:Radial Z a) (i:DivIndex K) (T:ℝ):
  avg Z j T i =
   (T⁻¹ • ∫ t in (0:ℝ)..T,Complex.exp (Complex.I*(i.2-j.2:ℝ)*t)) •
    if i.1=j.1 then shot a i else 0:=by
 rw [avg,DivArray.smul_apply,smul_assoc]
 congr 1
 change (DivArray.evalCLM i) (∫ t in (0:ℝ)..T,step Z j t)=_
 refine ((DivArray.evalCLM i).intervalIntegral_comp_comm (μ:=volume)
  ((cont j c).intervalIntegrable 0 T)).symm.trans ?_
 rw [← intervalIntegral.integral_smul_const]
 exact intervalIntegral.integral_congr fun t _ => step_apply j h i t
private lemma phase_bound (w:ℝ) {T:ℝ} (hT:0<T):
  ‖T⁻¹ • ∫ t in (0:ℝ)..T,Complex.exp (Complex.I*w*t)‖ ≤ 1:=by
 rw [norm_smul,norm_inv,Real.norm_of_nonneg hT.le,inv_mul_le_iff₀ hT]
 simpa [abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const
  (C:=1) (a:=0) (b:=T) (f:=fun t => Complex.exp (Complex.I*w*t))
  (fun t _ => by simp [Complex.norm_exp])
private lemma shot_bound (h:Radial Z a) (i:DivIndex K):
  ‖shot a i‖ ≤ ‖Z 0 1 i‖ := by
 have hd : (1:ℝ) ≤ i.1.d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne i.1.d)
 rw [h]
 simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,inv_one,map_one,
  shot,norm_smul,norm_div,Complex.norm_natCast]
 gcongr; exact div_le_self (norm_nonneg _) hd
open scoped Classical in
include c in
private lemma isolate (h:Radial Z a):
  ∃ X:DivArray K,(∀ i,X i=if i=j then shot a i else 0) ∧
   Tendsto (avg Z j) atTop (𝓝 X):=by
 refine DivArray.exists_limit (Z 0 1).hasSum_norm.summable ?_ (fun i => ?_)
 · filter_upwards [eventually_gt_atTop 0] with T hT i
   rw [avg_apply j c h]
   split
   · rw [norm_smul]
     refine pow_le_pow_left₀ (by positivity) ?_ _
     exact (mul_le_of_le_one_left (norm_nonneg _) (phase_bound _ hT)).trans (shot_bound h i)
   · simp
 · simp_rw [avg_apply j c h]
   convert! (tendsto_avg_exp (i.2-j.2)).smul_const (if i.1=j.1 then shot a i else 0) using 2
   by_cases he:i.1=j.1 <;> simp [Prod.ext_iff,he,sub_eq_zero,apply_ite (· • shot a i)]
include c in
private lemma trivial (h:Radial Z a) (hz:DivIndex.weight (K:=K) (1,0)=0):
  Tendsto (avg Z (1,0)) atTop (𝓝 0):=by
 obtain ⟨X,hX,ht⟩:=isolate (1,0) c h
 rwa [show X=0 from DivArray.ext fun i => by
  rw [hX,DivArray.zero_apply]; split
  · rename_i e; subst i; simp [shot,hz]
  · rfl] at ht
private def pair:DivIndex K:=(star j.1, -j.2)
variable (Z) in
private abbrev cone:=Submodule.span ℝ≥0 (Set.range (Function.uncurry Z))
omit [IsGalois ℚ K] in
private lemma cone_smul {v:DivArray K} (hv:v∈cone Z) {a:ℝ} (ha:0≤a):
  a•v∈cone Z:=
 (cone Z).smul_mem (⟨a,ha⟩:ℝ≥0) hv
omit [IsGalois ℚ K] in
private lemma combo (t:ℝ):
  (j.1.d:ℝ)•step Z (1,0) t +
   (1/2:ℝ)•(step Z j t+step Z (pair j) t)∈cone Z:=by
 have deq:(Nat.card Gal(K/ℚ):ℂ)⁻¹ = ↑((Nat.card Gal(K/ℚ):ℝ)⁻¹):=by push_cast; rfl
 simp only [step,pair,demod_star,demod_one,one_smul,deq,Complex.coe_smul]
 rw [← smul_add,smul_comm _ (Nat.card Gal(K/ℚ):ℝ)⁻¹,
  smul_comm (1/2:ℝ), ← smul_add]
 refine cone_smul ?_ (by positivity)
 rw [← Finset.sum_add_distrib,Finset.smul_sum,Finset.smul_sum, ← Finset.sum_add_distrib]
 refine (cone Z).sum_mem fun g _ => ?_
 rw [← add_smul,Complex.add_conj,Complex.coe_smul,smul_smul, ← add_smul]
 refine cone_smul (Submodule.subset_span ⟨⟨t,g⟩,rfl⟩) ?_
 have le:=(abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_demod j.1 j.2 t g))).1
 linarith
omit [IsGalois ℚ K] in
include c in
private lemma combo_avg {T:ℝ} (hT:0<T):
  (j.1.d:ℝ)•avg Z (1,0) T+(1/2:ℝ)•(avg Z j T+avg Z (pair j) T) ∈
   closure (cone Z:Set (DivArray K)):=by
 have cv:Convex ℝ (cone Z:Set (DivArray K)):=
  fun _ hv _ hw _ _ ha hb _ => (cone Z).add_mem (cone_smul hv ha) (cone_smul hw hb)
 have i (k):=(cont k c).intervalIntegrable (μ:=volume) 0 T
 have i₁:IntervalIntegrable (fun t => (j.1.d:ℝ)•step Z (1,0) t) volume 0 T:=
  (continuous_const.smul (cont (1,0) c)).intervalIntegrable ..
 have i₂:IntervalIntegrable
   (fun t => (1/2:ℝ)•(step Z j t+step Z (pair j) t)) volume 0 T:=
  (continuous_const.smul ((cont j c).add (cont _ c))).intervalIntegrable ..
 let f:=fun t => (j.1.d:ℝ)•step Z (1,0) t +
  (1/2:ℝ)•(step Z j t+step Z (pair j) t)
 have h:(⨍ t in (0:ℝ)..T,f t)∈closure (cone Z:Set (DivArray K)):=by
  rw [Set.uIoc_of_le hT.le]
  exact cv.set_average_mem_closure (by simp [hT]) (by simp) (.of_forall (combo j)) (i₁.add i₂).1
 rw [interval_average_eq,sub_zero] at h
 dsimp only [f] at h
 rwa [intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_smul,
  intervalIntegral.integral_smul,intervalIntegral.integral_add (i _) (i _),smul_add,
  smul_comm _ (j.1.d:ℝ),smul_comm _ (1/2:ℝ),smul_add T⁻¹] at h
private lemma shot_value (a:DivIndex K → ℂ) (i:DivIndex K):
  i.parity * ‖shot a i‖ ^ 2=i.coeff * ‖a i‖^2/(2*i.1.d):=by
 have k : ‖(1:i.1.Mat)‖ = √(i.1.d):=by
  simpa only [map_one] using norm_matrix i.1 (1:Gal(K/ℚ))
 rw [shot,norm_smul,norm_div,norm_mul,Complex.norm_natCast,k,Complex.norm_real,
  mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow,Real.norm_eq_abs,sq_abs,
  i.weight_sq]
 have hd:(i.1.d:ℝ)≠0:=NeZero.ne _
 calc
  _=(i.parity * |i.coeff|) * ‖a i‖^2/(2*i.1.d):=by field_simp
  _=_:=by rw [i.parity_abs]
open scoped Classical in
private lemma q_value (X Y:DivArray K)
  (hx : ∀ i,X i=if i=j then shot a i else 0)
  (hy : ∀ i,Y i=if i=pair j then shot a i else 0)
  (ha : ‖a (pair j)‖ = ‖a j‖):
  DivArray.q ((1/2:ℝ)•(X+Y)) =
   j.coeff * ‖a j‖^2/(4*j.1.d)*(if j=pair j then 2 else 1):=by
 rw [DivArray.q_smul]
 by_cases he:j=pair j
 · have hq:DivArray.q X=j.parity * ‖shot a j‖^2:=
    X.hasSum_q.unique ((hasSum_ite_eq j _).congr_fun fun i => by
     rw [hx]; split; · subst i; rfl
     simp)
   have hxy:X=Y:=DivArray.ext fun i => by rw [hx,hy, ← he]
   rw [ite_eq_left he, ← hxy, ← two_smul ℝ,DivArray.q_smul,hq,shot_value]
   ring
 · have hq:DivArray.q (X+Y)=j.parity * ‖shot a j‖^2 +
     (pair j).parity * ‖shot a (pair j)‖^2:=by
    refine (X+Y).hasSum_q.unique
     (((hasSum_ite_eq j _).add (hasSum_ite_eq (pair j) _)).congr_fun fun i => ?_)
    rw [DivArray.add_apply,hx,hy]
    by_cases h:i=j
    · subst i; simp [he]
    by_cases h':i=pair j
    · subst i; simp [h]
    simp [h,h']
   have hc:(pair j).coeff=j.coeff:=by simp [pair,DivIndex.coeff,signedOrder_star]
   have hd:(pair j).1.d=j.1.d:=by simp [pair]
   rw [ite_eq_right he,hq,shot_value,shot_value,hc,hd,ha]
   ring
include c in
lemma signed_coeff_nonneg (h:Radial Z a)
  (hz:DivIndex.weight (K:=K) (1,0)=0)
  (hpos:closure (Submodule.span ℝ≥0 (Set.range (Function.uncurry Z)):Set (DivArray K)) ⊆
   {Y | 0≤DivArray.q Y})
  (ha : ‖a (star j.1, -j.2)‖ = ‖a j‖)
  (hj:a j≠0):0≤j.coeff:=by
 obtain ⟨X,hX,hx⟩:=isolate j c h
 obtain ⟨Y,hY,hy⟩:=isolate (pair j) c h
 have ht:=((trivial c h hz).const_smul (j.1.d:ℝ)).add
  ((hx.add hy).const_smul (1/2:ℝ))
 rw [smul_zero,zero_add] at ht
 have hq:0≤DivArray.q ((1/2:ℝ)•(X+Y)):=
  hpos (isClosed_closure.mem_of_tendsto ht
   ((eventually_gt_atTop 0).mono fun T hT => combo_avg j c hT))
 by_contra! hn
 rw [q_value j X Y hX hY ha] at hq
 have hd:0<(j.1.d:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
 exact hq.not_gt (mul_neg_of_neg_of_pos
  (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by positivity)) (by positivity))
  (by split <;> norm_num))
end Radial
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level}
open TopologicalSpace
def Inverts (μ:Measure F.Time):Prop:=
 μ.map (·⁻¹)=μ.withDensity (fun x => ENNReal.ofReal x⁻¹.R)
def Composes (μ:Measure F.Time) (I J:Set F.Time) (r:ℝ):Prop:=
 Good I → Good J → Good (I*J) → Disjoint I (I*J) →
 0<r → (∀ x∈I,r≤x.R) →
 min (μ I) (ENNReal.ofReal r*μ J)≤μ (I*J)
structure Scene (C:Casting) (ω:Sample):Prop where
 project {F L:Level} (h:F≤L) (I:Set F.Time):
  MeasurableSet I → 1∉I → C.xi L ω (Level.restrTime h ⁻¹' I)=C.xi F ω I
 support (F:Level) (w:Place F):
  ω∈C.event F w → ∀ᵐ x ∂(C.xi F ω),x.g•w=w
 inverts (F:Level):Inverts (C.xi F ω)
 composes (F:Level) (I J:Set F.Time) (r:ℝ):Composes (C.xi F ω) I J r
private lemma bank (F:Level):
  ∃ S:Set (Set F.Time),S.Countable ∧ ∀ K U,IsCompact K → IsOpen U → K⊆U →
   1∉U → ∃ J∈S,Good J∧K⊆J∧J⊆U:=by
 obtain ⟨b,c,-,h⟩:=exists_countable_basis F.Time
 have:=c.to_subtype
 use range (fun t:Finset b => closure (⋃ i∈t,i.val)),countable_range _
 intro K U k u sub nu
 obtain ⟨L,l,kl,lu⟩:=exists_compact_between k u sub
 have cov:K ⊆ ⋃ i∈{i:b | i.val⊆L},i.val:=by
  intro x hx
  obtain ⟨V,v,xv,vl⟩:=h.exists_subset_of_mem_open (kl hx) isOpen_interior
  exact mem_iUnion₂.mpr ⟨⟨V,v⟩,vl.trans interior_subset,xv⟩
 obtain ⟨t,subt,tf,cover⟩:=k.elim_finite_subcover_image (fun i _ => h.isOpen i.prop) cov
 have jl:closure (⋃ i∈t,i.val)⊆L:=
  closure_minimal (iUnion₂_subset fun _ hi => subt hi) l.isClosed
 exact ⟨_,⟨tf.toFinset,by simp⟩,
  ⟨l.of_isClosed_subset isClosed_closure jl,fun m => nu (lu (jl m))⟩,
  cover.trans subset_closure,jl.trans lu⟩
variable {C:Casting}
private lemma slim {I:Set F.Time} {ω:Sample} {r} (i:Good I) (lt:C.xi F ω I<r):
  ∃ U,I⊆U∧IsOpen U∧1∉U∧C.xi F ω U<r:=by
 obtain ⟨K,k,ik,kc⟩:=exists_compact_between i.1 isOpen_compl_singleton
  (subset_compl_singleton_iff.mpr i.2)
 have:IsFiniteMeasure ((C.xi F ω).restrict K):=
  isFiniteMeasure_restrict.mpr (C.xi_finite ω ⟨k,subset_compl_singleton_iff.mp kc⟩).ne
 obtain ⟨U,sub,u,lu⟩:=I.exists_isOpen_lt_of_lt r ((Measure.restrict_apply_le K _).trans_lt lt)
 rw [Measure.restrict_apply u.measurableSet] at lu
 exact ⟨_,subset_inter sub ik,u.inter isOpen_interior,
  fun m => kc (interior_subset m.2) rfl,
  (measure_mono (inter_subset_inter_right U interior_subset)).trans_lt lu⟩
private lemma Law.compose' (h:C.Law) (I J:Set F.Time) (r:ℝ):
  ∀ᵐ ω ∂C.P,Composes (C.xi F ω) I J r:=by
 unfold Composes
 simp only [eventually_imp_distrib_left]
 intro i j k d p l
 filter_upwards [h.compose I J r i j k d p l] with ω hm
 replace hm:=ENNReal.ofReal_le_ofReal hm
 rwa [ENNReal.ofReal_min,ENNReal.ofReal_mul p.le,
  ofReal_measureReal (C.xi_finite _ i).ne,ofReal_measureReal (C.xi_finite _ j).ne,
  ofReal_measureReal (C.xi_finite _ k).ne] at hm
private lemma Law.compose_all (h:C.Law) (F:Level):
  ∀ᵐ ω ∂C.P, ∀ I J r,Composes (C.xi F ω) I J r:=by
 obtain ⟨S,c,s⟩:=bank F
 have:=c.to_subtype
 have ae : ∀ᵐ ω ∂C.P, ∀ I J:S, ∀ r:ℚ,Composes (C.xi F ω) I J r:=by
  simp only [ae_all_iff]
  exact fun I J r => h.compose' _ _ _
 filter_upwards [ae] with ω hω I J r i j k d p l
 have lim:Tendsto ENNReal.ofReal (𝓝[<] r) (𝓝 (ENNReal.ofReal r)):=
  ENNReal.continuous_ofReal.continuousWithinAt
 refine le_of_tendsto (tendsto_const_nhds.min (ENNReal.Tendsto.mul lim
  (.inr (C.xi_finite _ j).ne) tendsto_const_nhds (.inr ENNReal.ofReal_ne_top))) ?_
 filter_upwards [Ioo_mem_nhdsLT p] with a ha
 by_contra! bad
 obtain ⟨q,aq,qr⟩:=exists_rat_btwn ha.2
 obtain ⟨U,ku,u,un,lu⟩:=slim k bad
 obtain ⟨A,B,o,b,ia,kb,ab⟩:=normal_separation i.1.isClosed k.1.isClosed d
 obtain ⟨P,Q,po,qo,ip,jq,pq⟩:=generalized_tube_lemma i.1 j.1
  ((u.inter b).preimage continuous_mul)
  (fun x hx => subset_inter ku kb (mul_mem_mul hx.1 hx.2))
 have ne:IsOpen ({1}ᶜ:Set F.Time):=isOpen_compl_singleton
 obtain ⟨I',si,gi,ii,si'⟩:=s I _ i.1 (po.inter (o.inter
  ((isOpen_lt (continuous_const (y:=(q:ℝ))) TimeType.continuous_R).inter ne)))
  (fun x hx => ⟨ip hx,ia hx,qr.trans_le (l x hx),subset_compl_singleton_iff.mpr i.2 hx⟩)
  (fun m => m.2.2.2 rfl)
 obtain ⟨J',sj,gj,jj,sj'⟩:=s J _ j.1 (qo.inter ne)
  (subset_inter jq (subset_compl_singleton_iff.mpr j.2)) (fun m => m.2 rfl)
 have mul:I'*J'⊆U∩B:=by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact @pq (x,y) ⟨(si' hx).1,(sj' hy).1⟩
 have e:=hω ⟨I',si⟩ ⟨J',sj⟩ q gi gj
  ⟨gi.1.mul gj.1,fun m => un (mul m).1⟩
  (ab.mono (fun _ hx => (si' hx).2.1) (fun _ hy => (mul hy).2))
  (ha.1.trans aq) (fun _ hx => (si' hx).2.2.1.le)
 exact lu.not_ge <| (min_le_min (measure_mono ii) (mul_le_mul'
  (ENNReal.ofReal_le_ofReal aq.le) (measure_mono jj))).trans
  (e.trans (measure_mono (mul.trans inter_subset_left)))
lemma Law.scene (h:C.Law) : ∀ᵐ ω ∂C.P,C.Scene ω:=by
 filter_upwards [
  ae_all_iff.mpr fun F => ae_all_iff.mpr fun L =>
   ae_all_iff.mpr fun e:F≤L => h.project e,
  ae_all_iff.mpr fun F => ae_all_iff.mpr (h.support F),
  ae_all_iff.mpr h.inversion,ae_all_iff.mpr h.compose_all] with ω p s i c
 exact ⟨fun e => p _ _ e,s,i,c⟩
lemma paid_xi (C:Casting) {s:Set F.Time} (hs:MeasurableSet s):
  Paid C.P (fun ω => C.xi F ω s) (gammaTotal F s):=
 ⟨((C.xi F).measurable_coe hs).aemeasurable,C.lintegral_xi F hs⟩
variable {X:Type*} [MeasurableSpace X]
def Agree (μ ν:Measure X) (s:Set X):Prop:=μ.restrict s=ν.restrict s
namespace Agree
variable {μ ν:Measure X} {s t:Set X}
lemma apply (h:Agree μ ν s) (sub:t⊆s):μ t=ν t:=by
 rw [← Measure.restrict_eq_self μ sub,h,Measure.restrict_eq_self ν sub]
lemma mono (h:Agree μ ν s) (sub:t⊆s):Agree μ ν t:=by
 rw [Agree, ← Measure.restrict_restrict_of_subset sub,h,
  Measure.restrict_restrict_of_subset sub]
lemma of_null (a:μ s=0) (b:ν s=0):Agree μ ν s:=by
 rw [Agree,Measure.restrict_eq_zero.mpr a,Measure.restrict_eq_zero.mpr b]
lemma ext (hs:MeasurableSet s) (h : ∀ u,MeasurableSet u → u⊆s → μ u=ν u):
  Agree μ ν s:=by
 unfold Agree
 ext u hu
 rw [Measure.restrict_apply hu,Measure.restrict_apply hu]
 exact h _ (hu.inter hs) inter_subset_right
lemma singleton {x:X} (h:μ {x}=ν {x}):Agree μ ν {x}:=by
 rw [Agree,Measure.restrict_singleton,Measure.restrict_singleton,h]
lemma union (h:Agree μ ν s) (k:Agree μ ν t):Agree μ ν (s∪t):=
 Measure.restrict_union_congr.mpr ⟨h,k⟩
lemma iUnion {ι:Type*} [Countable ι] {u:ι → Set X} (h : ∀ i,Agree μ ν (u i)):
  Agree μ ν (⋃ i,u i):=
 Measure.restrict_iUnion_congr.mpr h
end Agree
namespace Inverts
variable {μ ν:Measure F.Time}
lemma apply (h:Inverts μ) {s} (hs:MeasurableSet s):
  μ s⁻¹ = ∫⁻ x in s,ENNReal.ofReal x⁻¹.R ∂μ:=by
 rw [← withDensity_apply _ hs, ← h,Measure.map_apply measurable_inv hs]
 rfl
lemma flip (h:Inverts μ) (k:Inverts ν) {s} (hs:MeasurableSet s)
  (eq:Agree μ ν s):Agree μ ν s⁻¹:=by
 apply Agree.ext hs.inv
 intro u hu sub
 rw [← inv_inv u,h.apply hu.inv,k.apply hu.inv,eq.mono (by simpa using inv_subset_inv.mpr sub)]
lemma gamma_smul (w:Place F) (r:ℝ≥0∞):Inverts (r•gamma F w):=by
 unfold Inverts
 ext s hs
 rw [Measure.map_apply measurable_inv hs,Measure.smul_apply,withDensity_apply _ hs,
  Measure.restrict_smul,lintegral_smul_measure]
 congr 1
 have e:=lintegral_gamma_inv F w ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs.inv)
 rw [lintegral_indicator hs.inv,setLIntegral_one] at e
 change gamma F w s⁻¹=_
 rw [← e, ← lintegral_indicator hs]
 apply lintegral_congr
 intro x
 by_cases hx:x∈s <;> simp [hx]
end Inverts
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
variable {u:Place ℚ}
def tick (p:FPlace ℚ) (n:ℕ):ℝ:=n*Real.log p.p
def bells (p:FPlace ℚ):Set ℝ:=
 tick p '' Ioi 0
def clean:Set ℝ:=Ioi 0 \ ⋃ p,bells p
def window:Place ℚ → Set ℝ
 | .finite p => bells p
 | .infinite _ => clean
def box (F:Level) (s:Set ℝ):Set F.Time:={x | x.t∈s}
variable {p q:FPlace ℚ}
lemma p_log_pos (p:FPlace ℚ):0<Real.log p.p:=
 Real.log_pos (by exact_mod_cast p.p.2.one_lt)
lemma tick_pos (p:FPlace ℚ) {n} (hn:0<n):0<tick p n:=
 mul_pos (Nat.cast_pos.mpr hn) (p_log_pos p)
lemma mem_bells (p:FPlace ℚ) {n} (hn:0<n):tick p n∈bells p:=
 mem_image_of_mem _ hn
lemma bells_countable (p:FPlace ℚ):(bells p).Countable:=(to_countable _).image _
lemma clean_meas:MeasurableSet clean:=measurableSet_Ioi.diff (countable_iUnion bells_countable).measurableSet
lemma clean_full : ∀ᵐ t ∂volume,0<t → t∈clean:=by
 rw [ae_iff]
 refine measure_mono_null ?_ ((countable_iUnion bells_countable).measure_zero _)
 exact fun _ h => by_contra fun n => h (fun p => ⟨p,n⟩)
lemma clean_near : ∃ δ>(0:ℝ),Ioo 0 δ⊆clean:=by
 use Real.log 2,Real.log_pos (by norm_num)
 intro t ht
 refine ⟨ht.1,fun m => ?_⟩
 obtain ⟨p,n,hn,rfl⟩:=mem_iUnion.mp m
 apply ht.2.not_ge
 exact (Real.log_le_log (by norm_num) (by exact_mod_cast p.p.2.two_le)).trans
  (le_mul_of_one_le_left (p_log_pos p).le (by exact_mod_cast Nat.succ_le_of_lt hn))
lemma bells_unique {t} (h:t∈bells p) (g:t∈bells q):p=q:=by
 obtain ⟨n,hn:0<n,rfl⟩:=h
 obtain ⟨m,-,e⟩:=g
 have hp:Nat.Prime p.p:=p.p.2
 have hq:Nat.Prime q.p:=q.p.2
 have hs:(q.p:ℕ)^m=(p.p:ℕ)^n:=
  Nat.cast_injective (R:=ℝ) (Real.log_injOn_pos
   (mem_Ioi.mpr (Nat.cast_pos.mpr (pow_pos hq.pos _)))
   (mem_Ioi.mpr (Nat.cast_pos.mpr (pow_pos hp.pos _))) (by simpa [Real.log_pow,tick] using e))
 have pe:p.p=q.p:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp
  (hp.dvd_of_dvd_pow (n:=m) (hs ▸ dvd_pow_self _ hn.ne')))
 rw [← p.below_self, ← q.below_self,FPlace.below_rat,FPlace.below_rat,pe]
lemma window_meas (u):MeasurableSet (window u):=by
 cases u
 · exact (bells_countable _).measurableSet
 · exact clean_meas
lemma window_pos (u):window u⊆Ioi 0:=by
 cases u
 · rintro _ ⟨n,hn,rfl⟩; exact tick_pos _ hn
 · exact sdiff_subset
lemma find_window {t:ℝ} (ht:0<t) : ∃ u,t∈window u:=by
 by_cases h:t ∈ ⋃ p,bells p
 · obtain ⟨p,h⟩:=mem_iUnion.mp h
   exact ⟨.finite p,h⟩
 · exact ⟨.infinite ratInf,ht,h⟩
lemma window_unique {v t} (hu:t∈window u) (hv:t∈window v):u=v:=by
 cases u <;> cases v
 · exact congrArg _ (bells_unique hu hv)
 · exact (hv.2 (mem_iUnion.mpr ⟨_,hu⟩)).elim
 · exact (hu.2 (mem_iUnion.mpr ⟨_,hv⟩)).elim
 · exact congrArg _ (Subsingleton.elim ..)
lemma gamma_window (w:Place F):
  ∀ᵐ x ∂gamma F w,0<x.t → x.t∈window (w.below ℚ):=by
 cases w with
 | finite w =>
   filter_upwards [ae_gamma_mem_deck w] with x hx pos
   obtain ⟨j,hj,-⟩:=hx
   change x.t=j*Real.log w.p at hj
   have hj':(0:ℝ)<j:=pos_of_mul_pos_left (by rwa [← hj]) (log_pos w).le
   lift j to ℕ using by exact_mod_cast hj'.le
   refine ⟨j,mem_Ioi.mpr (by exact_mod_cast hj'), ?_⟩
   rw [tick,w.p_below ℚ,hj]
   norm_cast
 | infinite w =>
   rw [ae_iff,gamma_infinite_apply]
   change (∫⁻ _ in {t | ¬(0<t → t∈clean)},_) +
    (∫⁻ _ in {t | ¬(0<t → t∈clean)},_)=0
   rw [Measure.restrict_eq_zero.mpr (ae_iff.mp clean_full)]
   simp
lemma gamma_wrong (w:Place F) (ne:w.below ℚ≠u):gamma F w (box F (window u))=0:=by
 refine measure_mono_null ?_ (ae_iff.mp (gamma_window w))
 exact fun _ hx h => ne (window_unique (h (window_pos _ hx)) hx)
variable {s t:Set ℝ}
lemma box_mono (h:s⊆t):box F s⊆box F t:=fun _ hx => h hx
lemma box_meas (hs:MeasurableSet s):MeasurableSet (box F s):=
 hs.preimage TimeType.measurable_t
lemma box_notMem (hs:s⊆Ioi 0):1∉box F s:=fun m => lt_irrefl (0:ℝ) (hs m)
lemma box_good (hs:IsCompact s) (hne:0∉s):Good (box F s):=
 ⟨TimeType.isCompact_preimage_t hs,hne⟩
lemma pull_box (e:F≤L):Level.restrTime e ⁻¹' box F s=box L s:=rfl
lemma Scene.axis (S:C.Scene ω) (F L:Level) (hs:MeasurableSet s) (h:s⊆Ioi 0):
  C.xi F ω (box F s)=C.xi L ω (box L s):=by
 rw [← S.project (L:=F⊔L) le_sup_left _ (box_meas hs) (box_notMem h),
  ← S.project (L:=F⊔L) le_sup_right _ (box_meas hs) (box_notMem h),pull_box,pull_box]
lemma axis_total (F L:Level) (hs:MeasurableSet s) (h:s⊆Ioi 0):
  gammaTotal F (box F s)=gammaTotal L (box L s):=by
 rw [← gammaTotal_preimage_restr (F:=F⊔L) le_sup_left (box_meas hs) (box_notMem h),
  ← gammaTotal_preimage_restr (F:=F⊔L) le_sup_right (box_meas hs) (box_notMem h),pull_box,pull_box]
lemma Inverts.assemble {μ ν:Measure F.Time} (h:Inverts μ) (k:Inverts ν)
  (w : ∀ u,Agree μ ν (box F (window u))):
  Agree μ ν (box F {0}ᶜ):=by
 have ag:Agree μ ν (box F (Ioi 0)):=(Agree.iUnion w).mono (by
  intro x hx
  exact mem_iUnion.mpr (find_window hx))
 apply (ag.union (h.flip k (box_meas measurableSet_Ioi) ag)).mono
 intro x hx
 rcases lt_or_gt_of_ne (show x.t≠0 from hx) with n|p
 · exact Or.inr (neg_pos.mpr n)
 · exact Or.inl p
lemma onLine_of_nonzero (C:Casting) (w:Place F) (a:ℝ)
  (eq:Agree (C.xi F ω) (ENNReal.ofReal a•gamma F w) (box F {0}ᶜ)):C.OnLine F w ω a:=by
 rw [OnLine,← Measure.restrict_smul]
 have one:Agree (C.xi F ω) (ENNReal.ofReal a•gamma F w) {1}:=
  Agree.of_null (C.xi_one F ω) (by simp)
 apply (eq.union one).mono
 intro x hx
 exact if h:x.t=0 then Or.inr (TimeType.ext h hx) else Or.inl h
end CurveBSD.BSD.P2.Wild.Casting
end
end
section
open Filter
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Degree Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
 [CompleteSpace X] [CompleteSpace Y]
 {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z} (F:Frame D E P l r)
include F
private lemma Frame.prefix_charge {z:Z} (hz:P.Rat z) {h:ℝ} (hh:0≤h)
  (hr:size z=h*size (⊤:X)) (hp : ∀ x,size (z⊓l x)≤h*size x)
  (s:ℝ):
  P.val z-s*size z≤h*D.val ⊤+size (⊤:X)*E.call s:=by
 let g (t:ℝ) (x:X):=
  P.val (z⊓l x)-(t+s)*size (z⊓l x)-size x*E.call s-h*D.call t
 have slice {a b:X} (ha:D.Rat a) (hb:D.Rat b) (hab:a≤b) (t:ℝ):
   g t b-g t a≤(D.call t-(D.val a-t*size a))*size (⊤:Y):=by
  have:Fact (a≤b):=⟨hab⟩
  have:Fact (l a≤l b):=⟨F.l_mono hab⟩
  have c:(D.interval ha hb).call t≤D.call t-(D.val a-t*size a):=
   interval_call_le _ _ (fun x _ _ hx ↦ by linarith only [le_call hx t])
  have bnd:=((charge (F.l_rat ha) (F.l_rat hb) (hz.inf (F.l_rat hb))
   inf_le_right (t+s)).trans (F.left_call ha hb _)).trans (conv_le_split _ _ t s)
  rw [inf_assoc,inf_eq_right.mpr (F.l_mono hab),size_Icc,Icc.coe_top] at bnd
  dsimp only [g]
  linarith only [bnd,mul_le_mul_of_nonneg_right c (size_nonneg (⊤:Y))]
 let G t:=g t (D.level t)
 have extend (t:ℝ) (x:X) (hx:D.Rat x) (h:D.level t≤x):g t x≤G t:=by
  simpa only [(D.wins_level t).2,sub_self,zero_mul,sub_nonpos] using
   slice (D.rat_level t) hx h t
 have mono:Monotone G:=by
  intro s₀ t₀ st
  rw [← sub_nonneg, ← sub_zero (0:ℝ)]
  apply P2.incr_le_incr (fun _ ↦ 0) G (fun t ↦ -h*size (D.level t)) st
  intro u t _ ut _
  have m:=extend t (D.level u) (D.rat_level u) (D.level_anti ut.le)
  dsimp only [G,g] at m ⊢
  linarith only [m,mul_le_mul_of_nonneg_left (hp (D.level u)) (sub_nonneg.mpr ut.le),
   mul_le_mul_of_nonneg_left ((D.wins_level t).subgradient u) hh]
 have nonpos (t:ℝ):G t≤0:=by
  rw [← zero_mul (size (⊤:Y))]
  apply ge_of_tendsto (D.lim_call.mul_const _)
  filter_upwards [eventually_ge_atTop t] with u hu
  refine (mono hu).trans ?_
  have m:=slice D.rat_bot (D.rat_level u) bot_le u
  have:g u ⊥≤0:=by simp [g,F.l_bot,mul_nonneg hh (D.call_nonneg u)]
  rw [val_bot,size_bot,mul_zero,sub_zero,sub_zero] at m
  dsimp only [G]
  linarith only [this,m]
 rw [← sub_nonpos, ← mul_zero h]
 refine ge_of_tendsto' (D.lim_put.const_mul h) fun t ↦ ?_
 have m:=(extend t ⊤ D.rat_top le_top).trans (nonpos t)
 unfold g at m
 rw [F.l_top,inf_top_eq,hr] at m
 rw [put,hr]
 linarith only [m]
noncomputable def Degree.penalty (E:Degree Y) (y:Y) (n:ℝ≥0):ℝ:=
 (E.tilt (gate y y n)).call n-n*size y
omit F in
lemma Degree.penalty_limit {y:Y} (hy:E.Rat y):
  Tendsto (fun n:ℕ ↦ E.penalty y n) atTop (𝓝 (E.val y)):=by
 have:Fact (y≤y):=⟨le_rfl⟩
 have z:(E.interval hy hy).call 0=0:=le_antisymm
  (interval_call_le _ _ fun _ h k _ ↦ by simp [k.antisymm h])
  (call_nonneg _ _)
 simpa [penalty,z] using gate_limit hy hy 0
private lemma Frame.prefix_penalty {z:Z} (hz:P.Rat z) (y:Y)
  (hr:size z=size y*size (⊤:X))
  (hp : ∀ x, size (z ⊓ l x) ≤ size y * size x) (n : ℝ≥0) :
  P.val z ≤ size y * D.val ⊤ + size (⊤ : X) * E.penalty y n
   + 2*(n:ℝ)*dirDist z (r y):=by
 have f:Frame D (E.tilt (gate y y n)) (P.tilt (gate (r y) (r y) n)) l r:=by
  simpa using! F.tilt [] (gate y y n)
 have h:=f.prefix_charge (hz.tilt _) (size_nonneg _) hr hp n
 rw [tilt_val _ _ hz,gate_score,hr] at h
 rw [penalty,dirDist,hr]
 linarith only [h]
lemma Frame.prefix_interval {a b:X} (ha:D.Rat a) (hb:D.Rat b) (hab:a≤b)
  {z:Z} (hz:P.Rat z) (h:l a≤z) (k:z≤l b) (y:Y)
  (hr:size z-size (l a)=size y*(size b-size a))
  (hp : ∀ x,a≤x → x≤b →
   size (z ⊓ l x) - size (l a) ≤ size y * (size x - size a)) (n : ℝ≥0) :
  P.val z - P.val (l a) ≤ size y * (D.val b - D.val a) +
   (size b-size a)*E.penalty y n+2*(n:ℝ)*dirDist z (l a⊔r y):=by
 have:Fact (a≤b):=⟨hab⟩
 have ab:=h.trans k
 have:Fact (l a≤l b):=⟨ab⟩
 let z':Icc (l a) (l b):=⟨z,h,k⟩
 have v:=(F.restrict ha hb).prefix_penalty
  ((P.interval_rat _ _ z').mpr hz) y hr
  (fun x ↦ hp x x.property.1 x.property.2) n
 have leak:dirDist z' (F.right a b y)=dirDist z (l a⊔r y):=by
  change (size z-size (l a))-(size (z⊓(l a⊔l b⊓r y))-size (l a))=_
  rw [inf_comm (l b), ← sup_inf_assoc_of_le _ ab,inf_comm _ (l b),
   ← inf_assoc,inf_eq_left.mpr k,dirDist]
  ring
 rw [interval_val _ _ _ hz,interval_top,leak] at v
 exact v
omit F [CompleteSpace Y]
namespace Degree
lemma penalty_le_iff {y:Y} {n:ℝ≥0} {b:ℝ}:
  E.penalty y n≤b ↔ ∀ x,E.Rat x → E.val x-n*dist x y≤b:=by
 rw [penalty,sub_le_iff_le_add]
 refine ⟨fun h x hx => ?_,fun h => call_le fun x hx => ?_⟩
 · have k:=(le_call (hx.tilt (gate y y n)) n).trans h
   rw [tilt_val _ _ hx,gate_score] at k
   rw [dist_eq_dirDist_add,dirDist,dirDist,inf_comm y]
   linarith only [k]
 · replace hx:=(E.tilt_rat ..).mp hx
   rw [tilt_val _ _ hx,gate_score]
   have k:=h x hx
   rw [dist_eq_dirDist_add,dirDist,dirDist,inf_comm y] at k
   linarith only [k]
lemma penalty_anti (E:Degree Y) (y):Antitone (E.penalty y):=
 fun _ _ h => penalty_le_iff.mpr fun x hx =>
  (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h)
   dist_nonneg)).trans (penalty_le_iff.mp le_rfl x hx)
lemma penalty_lipschitz (E:Degree Y) (n:ℝ≥0):
  LipschitzWith n (fun y => E.penalty y n):=by
 have oneWay (u v):E.penalty u n≤E.penalty v n+n*dist u v:=by
  apply penalty_le_iff.mpr
  intro x hx
  linarith only [penalty_le_iff.mp (le_refl (E.penalty v n)) x hx,
   mul_le_mul_of_nonneg_left (dist_triangle x u v) n.coe_nonneg]
 apply LipschitzWith.of_dist_le_mul
 intro u v
 rw [Real.dist_eq,abs_sub_le_iff]
 exact ⟨sub_le_iff_le_add'.mpr (oneWay _ _),
  sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact oneWay _ _)⟩
end Degree
end CurveBSD.BSD.H.Bundles
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
def inert (w:FPlace F):Prop:=
 w.inertiaOver ℚ=⊥∧w.frobOver ℚ≠1
structure Glass (w:Place F):Prop where
 two:F.degree=2
 at_prime (v):w = .finite v → inert v
lemma Glass.arch (w:IPlace F) (two:F.degree=2):Glass (.infinite w):=
 ⟨two,by simp⟩
lemma Glass.prime (w:FPlace F) (two:F.degree=2) (h:inert w):Glass (.finite w):=
 ⟨two,by rintro v ⟨⟩; exact h⟩
variable {w:Place F}
lemma conj_distinct (v:IPlace F):v.conjOver ℚ≠1:=
 Guard.conj_ne_one v
namespace Glass
variable (h:Glass w)
include h
lemma pair {g:F.G} (ne:g≠1) (k:F.G):k=1∨k=g:=by
 change k∈({1,g}:Set F.G)
 rw [eq_of_subset_of_ncard_le (subset_univ {1,g})
  (by rw [ncard_pair ne.symm,ncard_univ,Level.card_G,h.two])]
 exact mem_univ _
lemma fixed (g:F.G):g•w=w:=by
 cases w with
 | finite v =>
   rcases h.pair (h.at_prime v rfl).2 g with rfl|rfl
   · exact one_smul _ _
   · rw [Place.smul_finite,FPlace.mem_decompOver.mp (v.frobOver_mem ℚ)]
 | infinite v => rw [Place.smul_infinite,IPlace.smul_eq_iff.mpr (h.pair (conj_distinct v) g)]
lemma unique {v:Place F} (e:v.below ℚ=w.below ℚ):v=w:=by
 obtain ⟨g,rfl⟩:=Place.exists_smul_eq e.symm
 exact h.fixed g
lemma mass:F.mass w=1:=by
 have eq:{x:AbsPlace | x.res F=w}={x | x.base=w.below ℚ}:=by
  ext x
  simp only [Set.mem_ofPred_eq, ← x.below F]
  exact ⟨fun e => by rw [e],fun e => h.unique e⟩
 have m:=AbsPlace.measure_res F w
 rw [eq,AbsPlace.measure_base] at m
 rw [← ENNReal.toReal_ofReal (F.mass_pos w).le, ← m,ENNReal.toReal_one]
lemma total:Agree (gammaTotal F) (gamma F w) (box F (window (w.below ℚ))):=by
 apply Agree.ext (box_meas (window_meas _))
 intro s _ sub
 rw [gammaTotal_apply,tsum_eq_single w,h.mass,ENNReal.ofReal_one,one_mul]
 intro v hv
 rw [measure_mono_null sub (gamma_wrong v (fun e => hv (h.unique e))),mul_zero]
end Glass
def Clear (C:Casting) (ω:Sample) (w:Place F) (r:ℝ):Prop:=
 Agree (C.xi F ω) (ENNReal.ofReal r•gamma F w) (box F (window (w.below ℚ)))
def Clears (C:Casting) (w:Place F):Prop:=
 ∃ c,UnitPaid C.P c ∧ ∀ᵐ ω ∂C.P,C.Clear ω w (c ω)
def Detect (w:Place F):Prop:=
 ∃ s:Set ℝ,IsCompact s∧s⊆window (w.below ℚ) ∧
  gamma F w (box F s∩{x | x.g≠1})≠0
lemma Clear.axis {r} (cl:C.Clear ω w r) (glass:Glass w) (S:C.Scene ω) (L:Level)
  {s} (hs:MeasurableSet s) (sub:s⊆window (w.below ℚ)):
  C.xi L ω (box L s)=ENNReal.ofReal r*gammaTotal L (box L s):=by
 have pos:=sub.trans (window_pos _)
 rw [S.axis L F hs pos,axis_total L F hs pos,glass.total.apply (box_mono sub)]
 exact Agree.apply cl (box_mono sub)
lemma Clear.unique {r r'} {v:Place L}
  (cl:C.Clear ω w r) (glass:Glass w) (det:Detect w)
  (cl':C.Clear ω v r') (glass':Glass v) (S:C.Scene ω)
  (below:v.below ℚ=w.below ℚ) (hr:0≤r) (hr':0≤r'):
  r=r':=by
 obtain ⟨s,hs,sub,ne⟩:=det
 have e:=(cl.axis glass S F hs.measurableSet sub).symm.trans
  (cl'.axis glass' S F hs.measurableSet (by rwa [below]))
 rw [glass.total.apply (box_mono sub)] at e
 have nz:gamma F w (box F s)≠0:=fun z => ne (measure_mono_null inter_subset_left z)
 have b:Good (box F s):=box_good hs fun m => lt_irrefl (0:ℝ) (window_pos _ (sub m))
 exact (ENNReal.ofReal_eq_ofReal_iff hr hr').mp
  ((ENNReal.mul_left_inj nz (gamma_lt_top F w b.1 b.2).ne).mp e)
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w}
namespace CountablyIncomplete
lemma of_le_atTop {u:Ultrafilter ℕ} (hu:(u:Filter ℕ)≤atTop):
  CountablyIncomplete u:=
 ⟨id,tendsto_id.mono_left hu⟩
instance:CountablyIncomplete (Ultrafilter.of (atTop:Filter ℕ)):=
 of_le_atTop (Ultrafilter.of_le _)
lemma of_countable [Countable I] {u:Ultrafilter I} (hu:(u:Filter I)≤cofinite):
  CountablyIncomplete u:=by
 obtain ⟨f,hf⟩:=Countable.exists_injective_nat I
 exact ⟨f,(Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite.mono_left hu)⟩
instance [Infinite I] [Countable I]:CountablyIncomplete (hyperfilter I):=
 of_countable hyperfilter_le_cofinite
variable {u:Ultrafilter I}
lemma of_sets (s:ℕ → Set I) (hs : ∀ n,s n∈u) (h : ⋂ n,s n = ∅):
  CountablyIncomplete u:=by
 have hx (i) : ∃ n,i∉s n:=by
  by_contra! k
  have:i ∈ ⋂ n,s n:=Set.mem_iInter.mpr k
  rw [h] at this
  exact this
 choose k hk using hx
 refine ⟨k,tendsto_atTop.mpr fun n => ?_⟩
 have : ∀ᶠ i in u, ∀ m∈Set.Iio n,i∈s m:=
  (eventually_all_finite (Set.finite_Iio n)).mpr fun m _ => hs m
 exact this.mono fun i hi => not_lt.mp (fun hlt => hk i (hi _ hlt))
variable (u) [CountablyIncomplete u]
lemma diagonal (p:I → ℕ → Prop) (hp : ∀ n, ∀ᶠ i in u,p i n):
  ∃ k:I → ℕ,Tendsto k u atTop ∧ ∀ᶠ i in u,p i (k i):=by
 classical
 obtain ⟨k,hk⟩:=exists_tendsto (u:=u)
 refine ⟨fun i => Nat.findGreatest (p i) (k i),tendsto_atTop.mpr fun n => ?_, ?_⟩
 · filter_upwards [hp n,tendsto_atTop.mp hk n] with i hi ki
   exact Nat.le_findGreatest ki hi
 · filter_upwards [hp 0] with i hi
   exact Nat.findGreatest_spec (Nat.zero_le _) hi
lemma realize {A:I → Type*} [∀ i,Nonempty (A i)] (p:ℕ → (i:I) → A i → Prop)
  (hp : ∀ n, ∀ᶠ i in u, ∃ x, ∀ m≤n,p m i x):
  ∃ x : ∀ i,A i, ∀ n, ∀ᶠ i in u,p n i (x i):=by
 obtain ⟨k,hk,h⟩:=diagonal u (fun i n => ∃ x, ∀ m≤n,p m i x) hp
 classical
 let x (i):=if h : ∃ x, ∀ m≤k i,p m i x then h.choose else Classical.ofNonempty
 refine ⟨x,fun n => ?_⟩
 filter_upwards [h,tendsto_atTop.mp hk n] with i hi ki
 rw [show x i=hi.choose from dite_eq_left hi]
 exact hi.choose_spec n ki
lemma complete_of_edist {A:I → Type*} {B:Type*} [PseudoEMetricSpace B]
  (q:(∀ i,A i) → B) (hq:Function.Surjective q)
  (d : ∀ i,A i → A i → ℝ≥0∞)
  (hd : ∀ x y,Tendsto (fun i => d i (x i) (y i)) u (𝓝 (edist (q x) (q y)))):
  CompleteSpace B:=by
 apply UniformSpace.complete_of_cauchySeq_tendsto
 intro f hf
 choose x hx using fun n => hq (f n)
 obtain ⟨ε,_,hε,h0⟩:=exists_seq_strictAnti_tendsto' (show 0<(∞ : ℝ≥0∞) from bot_lt_top)
 obtain ⟨k,hk,h⟩:=diagonal u
  (fun i n => ∀ m≤n,d i (x m i) (x n i)≤edist (f m) (f n)+ε n) (by
   intro n
   apply (eventually_all_finite (Set.finite_Iic n)).mpr
   intro m _
   by_cases h:edist (f m) (f n) = ∞
   · simp [h]
   have ht:=hd (x m) (x n)
   rw [hx,hx] at ht
   exact ht.eventually (ge_mem_nhds (ENNReal.lt_add_right h (hε n).1.ne')))
 let y (i):=x (k i) i
 refine ⟨q y,EMetric.tendsto_nhds.mpr (fun δ hδ => ?_)⟩
 obtain ⟨δ',hδ',hlt⟩:=exists_between hδ
 obtain ⟨N,hN⟩:=EMetric.cauchySeq_iff.mp hf δ' hδ'
 filter_upwards [eventually_ge_atTop N] with m hm
 refine lt_of_le_of_lt ?_ hlt
 have ht:Tendsto (fun i => δ'+ε (k i)) u (𝓝 δ'):=by
  simpa only [add_zero,Function.comp_apply] using (h0.comp hk).const_add δ'
 rw [← hx m]
 refine le_of_tendsto_of_tendsto (hd (x m) y) ht ?_
 filter_upwards [h,tendsto_atTop.mp hk m] with i hi ki
 exact (hi m ki).trans (add_le_add (hN m hm _ (hm.trans ki)).le le_rfl)
end CountablyIncomplete
namespace Ultra
variable {C:I → Type u} [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
instance [CountablyIncomplete U.u]:Length.Complete U.UL:=
 .of_completeSpace fun X =>
  CountablyIncomplete.complete_of_edist U.u _ (U.cut_surjective X)
   (fun i S T => (U.L i).defect S T+(U.L i).defect T S)
   (fun S T => by rw [edist_dist]; exact U.tendsto_dist X S T)
open scoped ERankMetric
lemma tendsto_raw_edist (X:U.Raw) (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).defect (S i) (T i)+(U.L i).defect (T i) (S i)) U.u
   (𝓝 (edist (U.rawCut X S) (U.rawCut X T))):=by
 rw [edist_eq_edefect_add]
 exact (U.tendsto_edefect X S T).add (U.tendsto_edefect X T S)
instance [CountablyIncomplete U.u] (X:U.Raw):CompleteSpace (Subobject X):=
 CountablyIncomplete.complete_of_edist U.u _ (U.rawCut_surjective X)
  (fun i S T => (U.L i).defect S T+(U.L i).defect T S)
  (U.tendsto_raw_edist X)
end Ultra
end CurveBSD.BSD.SharedCat
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
namespace BSD.SharedCat.Ultra
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
abbrev transport:Transport C U.UL where
 P:=U.Bounded
 F:=U.Q
abbrev Rep:=U.transport.Rep
abbrev refl (A:U.UL):U.Rep A.rep A:=
 ⟨A.bounded,Iso.refl A⟩
lemma sub_cut (A:U.UL) (S : ∀ i,Subobject (A.rep i)):
  (U.refl A).Sub S (U.cut A S):=by
 rw [Transport.Rep.sub_iff,Transport.Rep.cut_def]
 change Subobject.push (𝟙 A) _=_
 rw [Subobject.push_id]
 exact (U.cut_def A S).symm
abbrev rawTransport:Transport C U.Raw where
 P:=⊤
 F:=(⊤:ObjectProperty (∀ i,C i)).ι ⋙ U.rawQ
 leftExact:=comp_preservesFiniteLimits _ _
 rightExact:=comp_preservesFiniteColimits _ _
abbrev RawRep:=U.rawTransport.Rep
abbrev rawRefl (A:U.Raw):U.RawRep A.rep A:=
 ⟨trivial,Iso.refl A⟩
end BSD.SharedCat.Ultra
namespace BSD.SharedCat.Transport.Rep
open CategoryTheory CategoryTheory Limits Subobject
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable {U:Ultra C}
section
variable {X Y : ∀ i,C i} {A B:U.UL}
variable {x:U.Rep X A} {y:U.Rep Y B}
variable {f f' : ∀ i,X i ⟶ Y i} {a a':A ⟶ B}
variable {S S' : ∀ i,Subobject (X i)} {T T':Subobject A}
lemma bounded (x:U.Rep X A):U.Bounded X:=x.property
abbrev base (x:U.Rep X A):U.UL:=⟨X,x.bounded⟩
abbrev baseIso (x:U.Rep X A):x.base ≅ A:=x.iso
end
section
variable {X Y : ∀ i,C i} {A B:U.Raw}
variable {x:U.RawRep X A} {y:U.RawRep Y B}
variable {f f' : ∀ i,X i ⟶ Y i} {a a':A ⟶ B}
variable {S S' : ∀ i,Subobject (X i)} {T T':Subobject A}
abbrev rawBase (x:U.RawRep X A):U.Raw:=let _:=x; ⟨X⟩
abbrev rawBaseIso (x:U.RawRep X A):x.rawBase ≅ A:=x.iso
end
variable [∀ i,Length (C i)]
variable {X Y : ∀ i,C i} {S S' : ∀ i,Subobject (X i)}
variable {f : ∀ i,X i ⟶ Y i}
section
variable {w:I → ℝ}
variable {A B:U.UL} {a:A ⟶ B} {T T':Subobject A}
variable {x:U.Rep X A} {y:U.Rep Y B}
end
variable {u:Ultrafilter I}
variable {A B:(Ultra.std C u).UL} {a:A ⟶ B} {T T':Subobject A}
variable {x:(Ultra.std C u).Rep X A} {y:(Ultra.std C u).Rep Y B}
end BSD.SharedCat.Transport.Rep
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild
open Set Real
structure Rate (ν:ℝ → ℝ → ℝ) (ρ:ℝ):Prop where
 nonneg:0≤ρ
 bound (τ:ℝ):0<τ → ∃ C:ℝ,
  (∀ l u,τ≤l → l≤u → ν l u≤ρ*(u-l)+C) ∧
  (∀ l u,l≤u → u ≤ -τ → ν l u≤C)
structure Slot (F:Level) where
 p:Profile
 h:ℝ
 reg:p.Regular F
 bound (y:F.Time):p.down F y≤h
 X:Strip F
 support {y:F.Time}:p.down F y≠0 → y∈X.set
variable {F:Level}
namespace Slot
variable (s:Slot F)
lemma bound' (y) : s.p y ≤ s.h := by
 rw [← s.reg.atLevel.down_resTime]
 apply s.bound
lemma nonneg : 0 ≤ s.p := s.reg.nonneg
lemma h_nonneg : 0 ≤ s.h := le_trans (s.nonneg 1) (s.bound' 1)
lemma support' {y} (hy:s.p y≠0):F.resTime y∈s.X.set:=
 s.support ((s.reg.atLevel.down_resTime y).trans_ne hy)
def coeff (t:Slot F):ℝ:=(s.h+t.h)*exp s.X.len
lemma coeff_nonneg (t) : 0 ≤ s.coeff t :=
 mul_nonneg (add_nonneg s.h_nonneg t.h_nonneg) (exp_pos _).le
end Slot
structure Pack (F:Level) where
 n:ℕ
 slot:Fin n → Slot F
 disjoint {i j}:i≠j → Disjoint (slot i).X.set (slot j).X.set
namespace Pack
variable (P:Pack F)
def p:Profile := ∑ i,(P.slot i).p
lemma reg:P.p.Regular F := .sum fun i _ => (P.slot i).reg
lemma nonneg:0≤P.p:=P.reg.nonneg
lemma slot_le (i):(P.slot i).p≤P.p:=
 Finset.single_le_sum (fun j _ => (P.slot j).nonneg) (Finset.mem_univ i)
def erase (i:Fin P.n):Profile := ∑ j∈Finset.univ.erase i,(P.slot j).p
lemma reg_erase (i):(P.erase i).Regular F := .sum fun j _ => (P.slot j).reg
lemma add_erase (i):(P.slot i).p+P.erase i=P.p:=
 Finset.add_sum_erase _ (fun j => (P.slot j).p) (Finset.mem_univ i)
lemma mu_p:P.p.mu = ∑ i,(P.slot i).p.mu:=Profile.mu_sum ..
lemma support {y} (h:P.p.down F y≠0) : ∃ i,y∈(P.slot i).X.set:=by
 rw [p,Profile.down_sum] at h
 obtain ⟨i,_,hi⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,(P.slot i).support hi⟩
lemma support_erase (i) {y} (h:(P.erase i).down F y≠0):
  ∃ j≠i,y∈(P.slot j).X.set:=by
 rw [erase,Profile.down_sum] at h
 obtain ⟨j,hj,hj'⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨j,(Finset.mem_erase.mp hj).1,(P.slot j).support hj'⟩
lemma erase_down {i y} (hy:y∈(P.slot i).X.set):(P.erase i).down F y=0:=by
 by_contra h
 obtain ⟨j,hj,h'⟩:=P.support_erase i h
 exact Set.disjoint_left.mp (P.disjoint hj) h' hy
lemma p_down {i y} (hy:y∈(P.slot i).X.set):P.p.down F y=(P.slot i).p.down F y:=by
 rw [← P.add_erase i,Profile.down_add,P.erase_down hy,add_zero]
end Pack
open scoped Pointwise
def dyes (B:Set F.G) (l u:ℝ):Set F.Time:=
 {x | x.t∈Set.Icc l u∧x.g∈B}
def hue (F:Level):Set F.Time:=dyes ({1}ᶜ) (-1) 1
lemma dyes_compact (B:Set F.G) (l u:ℝ):IsCompact (dyes B l u):=
 (TimeType.isCompact_preimage_t isCompact_Icc).inter_right
  ((Set.toFinite B).isClosed.preimage TimeType.continuous_g)
open MeasureTheory
open scoped ENNReal
namespace Pack
variable (P:Pack F)
def offset (i j:Fin P.n):Set F.Time:=
 ((P.slot i).X⁻¹*(P.slot j).X).set
open scoped Classical in
def line (i j:Fin P.n):F.Time → ℝ:=
 if i=j then 0 else (P.offset i j).indicator (fun _ => (P.slot i).coeff (P.slot j))
def bill (i:Fin P.n) (x:F.Time):ℝ:=
 Finset.univ.sup' (⟨i,Finset.mem_univ _⟩) (fun j => P.line i j x)
def tracks (i:Fin P.n):Set F.Time:=
 ⋃ j, ⋃ (_:i≠j),P.offset i j
def Tax (ν:ℝ → ℝ → ℝ) (B:Set F.G) (α β:ℝ):Prop:=
 ∀ i (μ:Measure F.Time) (c:ℝ),
  (∀ K,IsCompact K → 1∉K → μ K ≠ ∞) → 0≤c →
  (∀ l u,l≤u → 0∉Icc l u → μ.real (dyes (B⁻¹*B) l u)≤ν l u*c) →
  ∫ x,P.bill i x ∂μ≤α*μ.real (hue F)+β*c
def OrbitTax (w:FPlace F) (p:ℝ):Prop:=
 ∀ x:F.Time, ∑' y:Guard.orbit w x,ENNReal.ofReal
  (Guard.period w/Guard.index w*P.p.down F y)≤ENNReal.ofReal p
structure Harmonic (P:Pack F) (ν:ℝ → ℝ → ℝ) (ρ:ℝ) (B:Set F.G) (b A ε:ℝ):Prop where
 color (i):(P.slot i).X.g∈B
 after (i):A≤(P.slot i).X.a
 len (i):(P.slot i).X.len≤ε
 height (i):(P.slot i).h≤ε
 pos (i):0<(P.slot i).p.mu
 lower:b*B.ncard/F.degree-ε≤P.p.mu
 upper:P.p.mu≤b*B.ncard/F.degree
 tax:P.Tax ν B ε (ρ*b+ε)
namespace Harmonic
variable {P:Pack F} {ν:ℝ → ℝ → ℝ} {ρ:ℝ} {B:Set F.G} {b A ε:ℝ}
 (h:P.Harmonic ν ρ B b A ε)
include h
lemma support {y} (hy:P.p.down F y≠0):A≤y.t∧y.g∈B:=by
 obtain ⟨i,hi⟩:=P.support hy
 exact ⟨(h.after i).trans hi.1.1,by rw [hi.2]; exact h.color i⟩
end Harmonic
lemma offset_compact (i j):IsCompact (P.offset i j):=Strip.compact _
lemma tracks_compact (i):IsCompact (P.tracks i):=
 isCompact_iUnion (fun j => isCompact_iUnion (fun _ => P.offset_compact i j))
lemma tracks_avoid (i):(1:F.Time)∉P.tracks i:=by
 intro h
 obtain ⟨j,h⟩:=mem_iUnion.mp h
 obtain ⟨hne,h⟩:=mem_iUnion.mp h
 exact (Strip.one_notMem_inv_mul ..).mpr (P.disjoint hne) h
lemma line_le_bill (i j x):P.line i j x≤P.bill i x:=
 Finset.le_sup' (f:=fun j => P.line i j x) (Finset.mem_univ j)
lemma bill_nonneg (i x):0≤P.bill i x:=by simpa [line] using P.line_le_bill i i x
lemma bill_cases (i x):P.bill i x=0 ∨
  ∃ j,i≠j∧x∈P.offset i j∧P.bill i x=(P.slot i).coeff (P.slot j):=by
 obtain ⟨j,_,e⟩:=Finset.exists_mem_eq_sup' ⟨i,Finset.mem_univ _⟩ (fun j => P.line i j x)
 change P.bill i x=P.line i j x at e
 by_cases hl:i=j
 · left; simpa [line,hl] using e
 by_cases hx:x∈P.offset i j
 · right; exact ⟨j,hl,hx,by simpa [line,hl,hx] using e⟩
 · left; simpa [line,hl,hx] using e
lemma bill_support (i):Function.support (P.bill i)⊆P.tracks i:=by
 intro x hx
 obtain ⟨j,hj,hm,_⟩:=(P.bill_cases i x).resolve_left hx
 exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hm⟩⟩
lemma line_usc (i j):UpperSemicontinuous (P.line i j):=by
 unfold line; split
 · exact continuous_const.upperSemicontinuous
 · exact (P.offset_compact i j).isClosed.upperSemicontinuous_indicator (Slot.coeff_nonneg _ _)
open Filter Topology
lemma bill_usc (i):UpperSemicontinuous (P.bill i):=by
 intro x a ha
 have h : ∀ᶠ y in 𝓝 x, ∀ j,P.line i j y<a:=
  eventually_all.mpr fun j => P.line_usc i j x _ ((P.line_le_bill i j x).trans_lt ha)
 filter_upwards [h] with y hy
 exact (Finset.sup'_lt_iff _).mpr fun j _ => hy j
lemma bill_bound (i) : ∃ C, ∀ x,P.bill i x≤C:=by
 let c j:=(P.slot i).coeff (P.slot j)
 let C:=Finset.univ.sup' (⟨i,Finset.mem_univ _⟩) c
 have h (j):c j≤C:=Finset.le_sup' c (Finset.mem_univ j)
 refine ⟨C,fun x => ?_⟩
 rcases P.bill_cases i x with he | ⟨j,_,_,he⟩
 · exact he.trans_le ((Slot.coeff_nonneg _ _).trans (h i))
 · exact he.trans_le (h j)
lemma bill_integrable (i) (μ:Measure F.Time)
  (hμ : ∀ K,IsCompact K → 1∉K → μ K ≠ ∞):
  Integrable (P.bill i) μ:=by
 obtain ⟨C,hC⟩:=P.bill_bound i
 have hi:Integrable ((P.tracks i).indicator (fun _ => C)) μ:=
  (integrable_indicator_iff (P.tracks_compact i).measurableSet).mpr
   (integrableOn_const (hμ _ (P.tracks_compact i) (P.tracks_avoid i)))
 refine hi.mono' (P.bill_usc i).measurable.aestronglyMeasurable (.of_forall fun x => ?_)
 rw [Real.norm_of_nonneg (P.bill_nonneg i x)]
 by_cases hx:x∈P.tracks i
 · simpa [hx] using hC x
 · have he:P.bill i x=0:=by
    by_contra h
    exact hx (P.bill_support i h)
   simp [hx,he]
end Pack
end CurveBSD.BSD.P2.Wild
end
section
universe u
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open SharedCat CategoryTheory CategoryTheory Limits Filter Topology
variable {I:Type u}
def SlopeTight {L:I → Type u} [∀ i,Lattice (L i)] [∀ i,BoundedOrder (L i)]
  [∀ i,MetricSpace (L i)] [∀ i,LengthLattice (L i)]
  (u:Ultrafilter I) (w:I → ℝ) (d : ∀ i,Degree (L i)):Prop:=
 ∃ a b:ℝ,
  Tendsto (fun i => w i*(d i).put a) u (𝓝 0) ∧
  Tendsto (fun i => w i*(d i).call b) u (𝓝 0)
section
variable {L:I → Type u} [∀ i,Lattice (L i)] [∀ i,BoundedOrder (L i)]
  [∀ i,MetricSpace (L i)] [∀ i,LengthLattice (L i)]
structure SlopeUI (u:Ultrafilter I) (w:I → ℝ) (d : ∀ i,Degree (L i)):Prop where
 put:Tail u (fun i a => w i*(d i).put a)
 call:Tail u (fun i a => w i*(d i).call a)
lemma SlopeTight.ui {u w} {d : ∀ i,Degree (L i)} (h:SlopeTight u w d):SlopeUI u w d:=by
 obtain ⟨a,b,ha,hb⟩:=h
 exact ⟨.of_zero a ha, .of_zero b hb⟩
end
variable {C:I → Type u} [∀ i,SmallCategory (C i)] [∀ i,Abelian (C i)]
  [∀ i,Length (C i)] {U:Ultra C}
  (w:I → ℝ) (X:U.UL) (d : ∀ i,Degree (Subobject (X.rep i)))
structure Relaxed (D:Degree (Subobject X)):Prop where
 scaled:U.ScaledBy w
 le (S) {f:I → ℝ} {r:ℝ}:
  Tendsto f U.u (𝓝 r) →
  (∀ᶠ i in U.u,(d i).Rat (S i)∧f i≤w i*(d i).val (S i)) →
  ↑r≤D (U.cut X S)
 recover {s}:D.Rat s → ∃ S,
  U.cut X S=s∧(∀ᶠ i in U.u,(d i).Rat (S i)) ∧
  Tendsto (fun i => w i*(d i).val (S i)) U.u (𝓝 (D.val s))
 tendsto_top:Tendsto (fun i => w i*(d i).val ⊤) U.u (𝓝 (D.val ⊤))
namespace Relaxed
def Below (u:Ultrafilter I) (f:I → ℝ) (x:WithBot ℝ):Prop:=
 ∀ a:ℝ,x<a → ∀ᶠ i in u,f i<a
section
variable {u:Ultrafilter I} {f g:I → ℝ} {x y:WithBot ℝ} {r:ℝ}
lemma Below.of_le (h : ∀ a:ℝ,(∀ᶠ i in u,a≤f i) → ↑a≤x):Below u f x:=by
 intro a ha
 simp only [← not_le,Ultrafilter.eventually_not]
 exact fun h' => ha.not_ge (h _ h')
lemma Below.le (h:Below u f x) (hr:Tendsto g u (𝓝 r)) (hg:g ≤ᶠ[u] f):
  ↑r≤x:=by
 by_contra! hn
 obtain ⟨a,ha,h'⟩:=exists_between hn
 cases a
 · exact not_lt_bot ha
 obtain ⟨i,hg,hf,hi⟩:=(hg.and ((h _ ha).and
  (hr.eventually (le_mem_nhds (WithBot.coe_lt_coe.mp h'))))).exists
 exact hf.not_ge (hi.trans hg)
private lemma split (h:x+y < ↑r) : ∃ a b:ℝ,x<a∧y<b∧a+b=r:=by
 cases x <;> cases y
 · exact ⟨r,0,by simp⟩
 · rename_i y
   exact ⟨_,y+1,WithBot.bot_lt_coe _,WithBot.coe_lt_coe.mpr (lt_add_one _),
    sub_add_cancel _ _⟩
 · rename_i x
   exact ⟨x+1,_,WithBot.coe_lt_coe.mpr (lt_add_one _),WithBot.bot_lt_coe _, add_sub_cancel _ _⟩

 rename_i x y
 rw [← WithBot.coe_add,WithBot.coe_lt_coe] at h
 exact ⟨(r+x-y)/2,(r+y-x)/2,WithBot.coe_lt_coe.mpr (by linarith),
  WithBot.coe_lt_coe.mpr (by linarith),by ring⟩
lemma Below.add (h:Below u f x) (k:Below u g y):
  Below u (fun i => f i+g i) (x+y):=by
 intro a ha
 obtain ⟨b,c,hb,hc,rfl⟩:=split ha
 filter_upwards [h b hb,k c hc] with i hi hi'
 exact add_lt_add hi hi'
end
lemma below {w X d} {D:Degree (Subobject X)}
  (h:Relaxed (U:=U) w X d D) {S}
  (hS : ∀ᶠ i in U.u,(d i).Rat (S i)):
  Below U.u (fun i => w i*(d i).val (S i)) (D (U.cut X S)):=
 .of_le fun _ ha => h.le S tendsto_const_nhds (hS.and ha)
end Relaxed
namespace RelaxImpl
private def good (s:Subobject X) (a:ℝ):Prop:=
 ∃ S,U.cut X S=s ∧ ∀ᶠ i in U.u,(d i).Rat (S i)∧a≤w i*(d i).val (S i)
private structure Spec (c:Subobject X → WithBot ℝ):Prop where
 scaled:U.ScaledBy w
 upper {s a}:good w X d s a → ↑a≤c s
 lower {s} {a:ℝ} : ↑a<c s → good w X d s a
 bounded : ∃ b:ℝ, ∀ s,c s≤b
variable {w X d}
private lemma exists_spec (hw:U.ScaledBy w) (ht:SlopeUI U.u w d):
  ∃ c,Spec w X d c:=by
 obtain ⟨b,hb⟩:=ht.call _ zero_lt_one
 let r:=1 + |b| * len X
 have h {s a} (ha:good w X d s a):a≤r:=by
  obtain ⟨S,_,hS⟩:=ha
  apply ge_of_tendsto (tendsto_const_nhds.add ((hw.tendsto_len X).const_mul |b|))
  filter_upwards [hS,hw,hb] with i hi wi hb
  have e:b*size (S i) ≤ |b| * len (X.rep i):=
   mul_le_mul (le_abs_self _) (size_le_len _) (size_nonneg _) (abs_nonneg _)
  exact hi.2.trans (by
   have k:=(d i).le_call hi.1 b
   linarith only [hb,mul_le_mul_of_nonneg_left k wi.1,mul_le_mul_of_nonneg_left e wi.1])
 let v (s):Set (WithBot ℝ):={t | ∃ a,good w X d s a ∧ ↑a=t}
 have hv (s) : ↑r∈upperBounds (v s):=by
  rintro _ ⟨_,ha,rfl⟩
  exact WithBot.coe_le_coe.mpr (h ha)
 refine ⟨fun s => sSup (v s),hw,fun {s a} ha => le_csSup ⟨_,hv s⟩ ⟨_,ha,rfl⟩,
  ?_,r,fun s => csSup_le' (hv s)⟩
 intro s a ha
 obtain ⟨_,⟨a',⟨S,e,hS⟩,rfl⟩,hlt⟩:=exists_lt_of_lt_csSup' ha
 exact ⟨S,e,hS.mono fun _ hi => ⟨hi.1,(WithBot.coe_lt_coe.mp hlt).le.trans hi.2⟩⟩
variable {c:Subobject X → WithBot ℝ}
private lemma Spec.below (h:Spec w X d c) {S} (hS : ∀ᶠ i in U.u,(d i).Rat (S i)):
  Relaxed.Below U.u (fun i => w i*(d i).val (S i)) (c (U.cut X S)):=
 .of_le fun _ ha => h.upper ⟨S,rfl,hS.and ha⟩
variable [CountablyIncomplete U.u]
private lemma Spec.diagonal (h:Spec w X d c) {s} {a:ℝ}
  (ha : ∃ᶠ s' in 𝓝 s, ↑a≤c s'):
  ↑a≤c s ∧
  ∃ S,U.cut X S=s ∧
   (∀ᶠ i in U.u,(d i).Rat (S i)) ∧
   (∀ r<a, ∀ᶠ i in U.u,r<w i*(d i).val (S i)):=by
 obtain ⟨T,eT⟩:=U.cut_surjective X s
 obtain ⟨δ,hanti,hpos,hδ⟩:=exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
 let p (n:ℕ) (i:I) (S):=
  (d i).Rat S∧w i*dist S (T i)≤δ n∧a-δ n≤w i*(d i).val S
 have hp (n) : ∀ᶠ i in U.u, ∃ S, ∀ m≤n,p m i S:=by
  obtain ⟨t,ht,hd⟩:=(ha.and_eventually (Metric.ball_mem_nhds s (hpos n).1)).exists
  obtain ⟨S,rfl,hS⟩:=h.lower
   ((WithBot.coe_lt_coe.mpr (sub_lt_self a (hpos n).1)).trans_le ht)
  have kl:=h.scaled.tendsto_dist X S T
  rw [eT] at kl
  filter_upwards [hS,kl.eventually (ge_mem_nhds hd)] with i hi kd
  exact ⟨S i,fun _ hm => ⟨hi.1,kd.trans (hanti.antitone hm),
   (sub_le_sub_left (hanti.antitone hm) _).trans hi.2⟩⟩
 obtain ⟨S,hS⟩:=CountablyIncomplete.realize U.u p hp
 have eS:U.cut X S=s:=by
  rw [← dist_le_zero, ← eT]
  exact ge_of_tendsto hδ (.of_forall fun n =>
   le_of_tendsto (h.scaled.tendsto_dist X S T) ((hS n).mono fun _ hi => hi.2.1))
 have k (r:ℝ) (hr:r<a) : ∀ᶠ i in U.u,r<w i*(d i).val (S i):=by
  obtain ⟨n,hn⟩:=(hδ.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
  exact (hS n).mono fun _ hi => lt_of_lt_of_le (by linarith only [hn]) hi.2.2
 have rat:=(hS 0).mono fun _ hi => hi.1
 refine ⟨?_,S,eS,rat,k⟩
 by_contra! lt
 obtain ⟨r,hlt,hr⟩:=exists_between lt
 cases r
 · exact not_lt_bot hlt
 exact hlt.not_ge (h.upper ⟨S,eS,rat.and ((k _ (WithBot.coe_lt_coe.mp hr)).mono fun _ => le_of_lt)⟩)
private lemma Spec.recover (h:Spec w X d c) {s} {a:ℝ} (ha : ↑a=c s):
  ∃ S,U.cut X S=s ∧
   (∀ᶠ i in U.u,(d i).Rat (S i)) ∧
   Tendsto (fun i => w i*(d i).val (S i)) U.u (𝓝 a):=by
 obtain ⟨_,S,rfl,rat,k⟩:=h.diagonal (s:=s) (a:=a)
  (fun he => he.self_of_nhds ha.le)
 exact ⟨S,rfl,rat,tendsto_order.mpr ⟨k,fun r hr =>
  h.below rat r (ha ▸ WithBot.coe_lt_coe.mpr hr)⟩⟩
private lemma Spec.super (h:Spec w X d c) (s t):
  c s+c t≤c (s⊓t)+c (s⊔t):=by
 cases hs:c s
 · simp
 cases ht:c t
 · simp
 obtain ⟨S,rfl,hS,dS⟩:=h.recover hs.symm
 obtain ⟨T,rfl,hT,dT⟩:=h.recover ht.symm
 rw [← WithBot.coe_add, ← U.cut_inf, ← U.cut_sup]
 refine ((h.below ?_).add (h.below ?_)).le (dS.add dT) ?_
 · filter_upwards [hS,hT] with i hs ht using hs.inf ht
 · filter_upwards [hS,hT] with i hs ht using hs.sup ht
 filter_upwards [hS,hT,h.scaled] with i hs ht wi
 simpa only [mul_add] using mul_le_mul_of_nonneg_left (Degree.val_super hs ht) wi.1
private lemma Spec.bot (h:Spec w X d c) (ht:SlopeUI U.u w d):
  c ⊥=0:=by
 have hz : ↑(0:ℝ)≤c ⊥:=
  h.upper ⟨fun _ => ⊥,U.cut_bot _, .of_forall (by simp)⟩
 refine le_antisymm ?_ hz
 cases e:c ⊥
 · exact bot_le
 rename_i a
 obtain ⟨S,hS,rat,k⟩:=h.recover e.symm
 have hs:=h.scaled.tendsto_size X S
 rw [hS,size_bot] at hs
 refine WithBot.coe_le_coe.mpr (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
 obtain ⟨b,hb⟩:=ht.call _ hε
 have ha:=k.sub (hs.const_mul b)
 rw [mul_zero,sub_zero] at ha
 apply le_of_tendsto ha
 filter_upwards [rat,h.scaled,hb] with i hi wi hb
 linarith only [hb,mul_le_mul_of_nonneg_left (Degree.le_call hi b) wi.1]
private lemma Spec.top (h:Spec w X d c) (ht:SlopeUI U.u w d):
  ∃ a:ℝ,c ⊤ = ↑a∧Tendsto (fun i => w i*(d i).val ⊤) U.u (𝓝 a):=by
 have upper:=h.below (S:=fun _ => ⊤) (.of_forall fun i => (d i).rat_top)
 rw [U.cut_top] at upper
 have hs:=h.scaled.tendsto_size X (fun _ => ⊤)
 rw [U.cut_top] at hs
 cases e:c ⊤
 · obtain ⟨b,hb⟩:=ht.put _ zero_lt_one
   have kl:=upper.le ((hs.const_mul b).sub_const 1) (by
    filter_upwards [h.scaled,hb] with i hi hb
    unfold Degree.put at hb
    linarith only [hb,mul_nonneg hi.1 ((d i).call_nonneg b)])
   rw [e] at kl
   exact ((WithBot.bot_lt_coe _).not_ge kl).elim
 rename_i a
 obtain ⟨S,eS,rat,k⟩:=h.recover e.symm
 have hs':=h.scaled.tendsto_size X S
 rw [eS] at hs'
 refine ⟨a,rfl,tendsto_order.mpr ⟨fun r hr => ?_,
  fun r hr => upper r (by rw [e]; exact WithBot.coe_lt_coe.mpr hr)⟩⟩
 obtain ⟨r',hrr',hr'⟩:=exists_between hr
 obtain ⟨b,hb⟩:=ht.put _ (sub_pos.mpr hrr')
 have low:=k.add ((hs.sub hs').const_mul b)
 rw [sub_self,mul_zero,add_zero] at low
 filter_upwards [low.eventually (lt_mem_nhds hr'),rat,h.scaled,hb] with i hi hir wi hb
 unfold Degree.put at hb
 linarith only [hb,hi,mul_le_mul_of_nonneg_left (Degree.le_call hir b) wi.1]
end RelaxImpl
open RelaxImpl in
lemma exists_relaxed [CountablyIncomplete U.u]
  (hw:U.ScaledBy w) (ht:SlopeUI U.u w d):
  ∃ D,Relaxed w X d D:=by
 obtain ⟨c,h⟩:=exists_spec hw ht
 obtain ⟨a,ha,htop⟩:=h.top ht
 let D:Degree (Subobject X):={
  toFun:=c
  bot:=h.bot ht
  top:=ha ▸ WithBot.coe_ne_bot
  bounded:=h.bounded
  supermodular:=h.super
  closed _:=isClosed_iff_frequently.mpr fun _ hs => (h.diagonal hs).1 }
 refine ⟨D,hw,fun _ _ _ hf he => ?_,fun hs => h.recover hs.coe, ?_⟩
 · exact (h.below (he.mono fun _ hi => hi.1)).le hf (he.mono fun _ hi => hi.2)
 · rw [show D.val ⊤=a from WithBot.coe_eq_coe.mp (D.rat_top.coe.trans ha)]
   exact htop
namespace Relaxed
variable {w X d} {D:Degree (Subobject X)}
  (h:Relaxed w X d D)
include h
private lemma call_above {a b:ℝ} (hb:b<D.call a):
  ∀ᶠ i in U.u,b<w i*(d i).call a:=by
 obtain ⟨s,hs,k⟩ : ∃ s,D.Rat s∧b<D.val s-a*size s:=by
  by_contra! k
  exact hb.not_ge (Degree.call_le k)
 obtain ⟨T,rfl,hr,ht⟩:=h.recover hs
 have hc:=ht.sub ((h.scaled.tendsto_size X T).const_mul a)
 filter_upwards [hc.eventually (lt_mem_nhds k),h.scaled,hr] with i hi wi ri
 linarith only [hi,mul_le_mul_of_nonneg_left (Degree.le_call ri a) wi.1]
lemma wins {a:ℝ} {S} (hw : ∀ᶠ i in U.u,(d i).Wins a (S i)):
  D.Wins a (U.cut X S):=by
 have hb:=h.below (hw.mono fun _ hi => hi.rat)
 have hl : ↑(D.call a+a*size (U.cut X S))≤D (U.cut X S):=by
  by_contra! k
  obtain ⟨z,hz,hz'⟩:=exists_between k
  cases z
  · exact not_lt_bot hz
  rename_i z
  obtain ⟨r,hr,hr'⟩:=exists_between (sub_lt_iff_lt_add.mpr (WithBot.coe_lt_coe.mp hz'))
  have ts:=(h.scaled.tendsto_size X S).const_mul a
  obtain ⟨i,hc,hd,hs,wi⟩:=((h.call_above hr').and ((hb z hz).and
   ((ts.eventually (lt_mem_nhds (sub_lt_comm.mp hr))).and hw))).exists
  rw [← wi.2] at hc
  linarith only [hc,hd,hs]
 obtain ⟨hr,hv⟩:=Degree.coe_le_iff.mp hl
 exact Degree.wins_of_ge hr (le_sub_iff_add_le.mpr hv)
variable [∀ i,Length.Complete (C i)]
lemma tendsto_call (a:ℝ):
  Tendsto (fun i => w i*(d i).call a) U.u (𝓝 (D.call a)):=by
 refine tendsto_order.mpr ⟨fun _ => h.call_above,fun b hb => ?_⟩
 let S (i):=(d i).level a
 have hw (i):(d i).Wins a (S i):=(d i).wins_level a
 have W:=h.wins (.of_forall hw)
 have k:=h.below (.of_forall fun i => (hw i).rat)
 have hs:=(h.scaled.tendsto_size X S).const_mul a
 obtain ⟨r,hr,hr'⟩:=exists_between (show D.val (U.cut X S)<b+a*size (U.cut X S)
  from sub_lt_iff_lt_add.mp (W.2 ▸ hb))
 have hv:=k r (W.rat.coe ▸ WithBot.coe_lt_coe.mpr hr)
 filter_upwards [hv,hs.eventually (lt_mem_nhds (sub_lt_iff_lt_add'.mpr hr'))]
  with i hi hi'
 rw [← (hw i).2]
 linarith only [hi,hi']
lemma tendsto_put (a:ℝ):
  Tendsto (fun i => w i*(d i).put a) U.u (𝓝 (D.put a)):=by
 have hs:=h.scaled.tendsto_size X (fun _ => ⊤)
 rw [U.cut_top] at hs
 unfold Degree.put
 exact ((h.tendsto_call a).sub (h.tendsto_top.sub (hs.const_mul a))).congr fun _ => by ring
end Relaxed
namespace Tilt
def Fits (p : ∀ i,Tilt (Subobject (X.rep i))) (t:Tilt (Subobject X)):Prop:=
 ∀ S,Tendsto (fun i => w i*(p i).score (S i)) U.u
  (𝓝 (t.score (U.cut X S)))
variable {w X}
lemma fits_nil:Fits w X (fun _ => []) []:=by
 intro S
 simp
lemma Fits.cons {p t} (h:Fits w X p t) (hw:U.ScaledBy w) (T) (a):
  Fits w X (fun i => (T i,a) :: p i) ((U.cut X T,a)::t):=by
 intro S
 simp only [score_cons, ← U.cut_inf]
 exact (((hw.tendsto_size X _).const_mul _).add (h S)).congr fun i => by ring
lemma Fits.append {p q t z} (h:Fits w X p t) (k:Fits w X q z):
  Fits w X (fun i => p i ++ q i) (t ++ z):=by
 intro S
 simpa only [score_append,mul_add] using (h S).add (k S)
variable {A:Type*} (hw:U.ScaledBy w)
include hw
lemma fits_via (p:Tilt A) {f : ∀ i,A → Subobject (X.rep i)} {g}
  (h : ∀ a,U.cut X (fun i => f i a)=g a):
  Fits w X (fun i => p.via (f i)) (p.via g):=by
 induction p with
 | nil => exact fits_nil
 | cons i _ ih =>
   rw [via_cons, ← h i.1]
   exact ih.cons hw _ _
end Tilt
lemma Relaxed.tilt {w X d} {D:Degree (Subobject X)}
  (h:Relaxed (U:=U) w X d D) {p t} (ht:Tilt.Fits w X p t):
  Relaxed w X (fun i => (d i).tilt (p i)) (D.tilt t) where
 scaled:=h.scaled
 le S _ _ hf ha:=by
  have k:=h.le S (hf.sub (ht S)) (by
   filter_upwards [ha] with i hi
   have hr:=((d i).tilt_rat ..).mp hi.1
   have hk:=hi.2
   rw [(d i).tilt_val _ hr,mul_add] at hk
   exact ⟨hr,sub_le_iff_le_add.mpr hk⟩)
  obtain ⟨hr,hk⟩:=Degree.coe_le_iff.mp k
  refine Degree.coe_le_iff.mpr ⟨hr.tilt _, ?_⟩
  rw [D.tilt_val _ hr]
  exact sub_le_iff_le_add.mp hk
 recover {s} hs:=by
  have hr:=(D.tilt_rat _ _).mp hs
  obtain ⟨S,rfl,rat,k⟩:=h.recover hr
  refine ⟨S,rfl,rat.mono (fun _ hi => hi.tilt _), ?_⟩
  rw [D.tilt_val _ hr]
  refine (k.add (ht S)).congr' ?_
  filter_upwards [rat] with i hi
  rw [(d i).tilt_val _ hi,mul_add]
 tendsto_top:=by
  have k:=ht (fun _ => ⊤)
  rw [U.cut_top] at k
  rw [D.tilt_val _ D.rat_top]
  exact (h.tendsto_top.add k).congr fun i => by
   rw [(d i).tilt_val _ (d i).rat_top,mul_add]
end CurveBSD.BSD.H.Bundles
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2.H
open CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
abbrev U (A:I → Arith.{v}) (u:Ultrafilter I):=
 Ultra.std (fun i => (A i).G) u
structure Fam (A:I → Arith.{v}) (u:Ultrafilter I) where
 rep : ∀ i,(A i).C
 bundle : ∀ i,Bundle (rep i)
 bound : ∃ M, ∀ᶠ i in u,mass (rep i)≤M
 h0:Tail u (fun i => H0 (rep i))
 h1:Tail u (fun i => H1 (rep i))
namespace Fam
noncomputable instance projection1622L43p1:BsdAux.TypeOf (@bundle) := @bundle
abbrev gen (X:Fam A u):(U A u).UL:=
 ⟨fun i => (A i).η.obj (X.rep i),Ultra.std_bounded X.bound.choose_spec⟩
lemma mass_tends (X:Fam A u):
  Tendsto (fun i => mass (X.rep i)) u (𝓝 (len X.gen)):=
 Ultra.std_tendsto_len X.gen
structure Hom (X Y:Fam A u) where
 rep : ∀ i,X.rep i ⟶ Y.rep i
lemma Hom.ext {X Y:Fam A u} {a₁ a₂:Hom X Y}
  (h1:a₁.rep=a₂.rep):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Hom.mk.injEq]
 exact h1
instance:SmallCategory (Fam A u) where
 Hom:=Hom
 id _:=⟨fun _ => 𝟙 _⟩
 comp f g:=⟨fun i => f.rep i ≫ g.rep i⟩
 id_comp _:=Hom.ext (funext fun _ => Category.id_comp _)
 comp_id _:=Hom.ext (funext fun _ => Category.comp_id _)
 assoc _ _ _:=Hom.ext (funext fun _ => Category.assoc ..)
variable {X Y Z:Fam A u}
lemma hom_ext {f g:X ⟶ Y} (h : ∀ i,f.rep i=g.rep i):f=g:=
 Hom.ext (funext h)
@[simp] lemma id_rep (X:Fam A u) (i):Hom.rep (𝟙 X) i=𝟙 _:=rfl
@[simp] lemma comp_rep (f:X ⟶ Y) (g:Y ⟶ Z) (i):
  (f ≫ g).rep i=f.rep i ≫ g.rep i:=rfl
def homEquiv:(X ⟶ Y) ≃ ∀ i,X.rep i ⟶ Y.rep i where
 toFun:=Hom.rep
 invFun:=Hom.mk
 left_inv _:=rfl
 right_inv _:=rfl
instance:Preadditive (Fam A u) :=
 { homGroup _ _:=homEquiv.addCommGroup
 , add_comp _ _ _ _ _ _:=hom_ext fun _ => Preadditive.add_comp ..
 , comp_add _ _ _ _ _ _:=hom_ext fun _ => Preadditive.comp_add .. }
@[simp] lemma zero_rep (X Y:Fam A u) (i):(0:X ⟶ Y).rep i=0:=rfl
@[simp] lemma add_rep (f g:X ⟶ Y) (i):(f+g).rep i=f.rep i+g.rep i:=rfl
@[simp] lemma neg_rep (f:X ⟶ Y) (i):(-f).rep i = -f.rep i:=rfl
abbrev ev (A:I → Arith.{v}) (u:Ultrafilter I) (i:I):
  Fam A u ⥤ (A i).C where
 obj X:=X.rep i
 map f:=f.rep i
instance ev_additive (i):(ev A u i).Additive where
 map_add:=by intros; rfl
def iso (X Y:Fam A u) (e : ∀ i,X.rep i ≅ Y.rep i):X ≅ Y where
 hom:=⟨fun i => (e i).hom⟩
 inv:=⟨fun i => (e i).inv⟩
 hom_inv_id:=hom_ext fun _ => Iso.hom_inv_id _
 inv_hom_id:=hom_ext fun _ => Iso.inv_hom_id _
@[simp] lemma iso_hom_rep (e : ∀ i,X.rep i ≅ Y.rep i) (i):
  (iso X Y e).hom.rep i=(e i).hom:=rfl
@[simp] lemma iso_inv_rep (e : ∀ i,X.rep i ≅ Y.rep i) (i):
  (iso X Y e).inv.rep i=(e i).inv:=rfl
abbrev ofNeutral (x : ∀ i,(A i).C) [∀ i,Neutral (x i)]
  (h : ∃ M, ∀ᶠ i in u,mass (x i)≤M):Fam A u where
 rep:=x
 bundle _:=by infer_instance
 bound:=h
 h0 := .of_zero 0 (by simp [H0_neutral])
 h1 := .of_zero 0 (by simp [H1_neutral _ le_rfl])
abbrev fixed (u:Ultrafilter I) {B:Arith.{v}} (x:B.C) [Bundle x]:
  Fam (fun _ => B) u where
 rep _:=x
 bundle _:=inferInstance
 bound:=⟨mass x, .of_forall fun _ => le_rfl⟩
 h0:=by
  intro ε hε
  obtain ⟨a,ha⟩:=((lim_H0 x).eventually (gt_mem_nhds hε)).exists
  exact ⟨a, .of_forall fun _ => ha⟩
 h1:=by
  intro ε hε
  obtain ⟨a,ha⟩:=((lim_H1 x).eventually (gt_mem_nhds hε)).exists
  exact ⟨a, .of_forall fun _ => ha⟩
abbrev sum (X Y:Fam A u):Fam A u where
 rep i:=X.rep i ⊞ Y.rep i
 bundle _:=by infer_instance
 bound:=by
  obtain ⟨m,h⟩:=X.bound
  obtain ⟨n,k⟩:=Y.bound
  refine ⟨m+n, ?_⟩
  filter_upwards [h,k] with i hi ki
  rw [mass_biprod]
  exact add_le_add hi ki
 h0:=X.h0.add Y.h0 (fun a b => ⟨min a b, .of_forall fun i => by
  rw [H0_biprod]
  exact add_le_add (monotone_H0 _ (min_le_left ..)) (monotone_H0 _ (min_le_right ..))⟩)
 h1:=X.h1.add Y.h1 (fun a b => ⟨max a b, .of_forall fun i => by
  rw [H1_biprod]
  exact add_le_add (antitone_H1 _ (le_max_left ..)) (antitone_H1 _ (le_max_right ..))⟩)
def sumBicone (X Y:Fam A u):BinaryBicone X Y where
 pt:=X.sum Y
 fst:=⟨fun _ => biprod.fst⟩
 snd:=⟨fun _ => biprod.snd⟩
 inl:=⟨fun _ => biprod.inl⟩
 inr:=⟨fun _ => biprod.inr⟩
 inl_fst:=hom_ext fun _ => biprod.inl_fst
 inl_snd:=hom_ext fun _ => biprod.inl_snd
 inr_fst:=hom_ext fun _ => biprod.inr_fst
 inr_snd:=hom_ext fun _ => biprod.inr_snd
lemma sum_total (X Y:Fam A u):
  (X.sumBicone Y).fst ≫ (X.sumBicone Y).inl +
   (X.sumBicone Y).snd ≫ (X.sumBicone Y).inr=𝟙 _:=
 hom_ext fun _ => biprod.total
instance:HasBinaryBiproducts (Fam A u):=
 ⟨fun X Y => hasBinaryBiproduct_of_total _ (sum_total X Y)⟩
variable [∀ i,FrameCompat (A i)]
abbrev product (X Y:Fam A u):Fam A u where
 rep i:=X.rep i ⊗ Y.rep i
 bundle _:=by infer_instance
 bound:=by
  obtain ⟨m,h⟩:=X.bound
  obtain ⟨n,k⟩:=Y.bound
  refine ⟨m*n, ?_⟩
  filter_upwards [h,k] with i hi ki
  rw [mass_tensor]
  exact mul_le_mul hi ki (mass_nonneg _) ((mass_nonneg _).trans hi)
 h0:=by
  have : ∀ i,TensorSlope (A i):=fun _ => FrameCompat.tensorSlope _
  refine (X.h0.mul (fun _ => mass_nonneg _) Y.bound).add
   (Y.h0.mul (fun _ => mass_nonneg _) X.bound) (fun a b => ⟨a+b, .of_forall fun i => ?_⟩)
  rw [mul_comm (H0 (Y.rep i) _)]
  exact H0_tensor_le ..
 h1:=by
  have : ∀ i,TensorSlope (A i):=fun _ => FrameCompat.tensorSlope _
  refine (X.h1.mul (fun _ => mass_nonneg _) Y.bound).add
   (Y.h1.mul (fun _ => mass_nonneg _) X.bound) (fun a b => ⟨a+b, .of_forall fun i => ?_⟩)
  rw [mul_comm (H1 (Y.rep i) _)]
  exact H1_tensor_le ..
instance:MonoidalCategoryStruct (Fam A u) where
 tensorObj:=product
 whiskerLeft X _ _ f:=⟨fun _ => X.rep _ ◁ f.rep _⟩
 whiskerRight f X:=⟨fun _ => f.rep _ ▷ X.rep _⟩
 tensorHom f g:=⟨fun _ => f.rep _ ⊗ₘ g.rep _⟩
 tensorUnit:=ofNeutral (fun i => 𝟙_ (A i).C) ⟨1,by simp⟩
 associator _ _ _:=iso _ _ (fun _ => α_ _ _ _)
 leftUnitor _:=iso _ _ (fun _ => λ_ _)
 rightUnitor _:=iso _ _ (fun _ => ρ_ _)
instance:MonoidalCategory (Fam A u) where
 tensorHom_def _ _:=hom_ext fun _ => tensorHom_def ..
 id_tensorHom_id _ _:=hom_ext fun _ => id_tensorHom_id ..
 tensorHom_comp_tensorHom _ _ _ _:=hom_ext fun _ => tensorHom_comp_tensorHom ..
 whiskerLeft_id _ _:=hom_ext fun _ => whiskerLeft_id ..
 id_whiskerRight _ _:=hom_ext fun _ => id_whiskerRight ..
 associator_naturality _ _ _:=hom_ext fun _ => associator_naturality ..
 leftUnitor_naturality _:=hom_ext fun _ => leftUnitor_naturality ..
 rightUnitor_naturality _:=hom_ext fun _ => rightUnitor_naturality ..
 pentagon _ _ _ _:=hom_ext fun _ => pentagon ..
 triangle _ _:=hom_ext fun _ => triangle ..
open BraidedCategory in
instance:BraidedCategory (Fam A u) where
 braiding _ _:=iso _ _ (fun _ => β_ _ _)
 braiding_naturality_right _ _ _ _:=hom_ext fun _ => braiding_naturality_right ..
 braiding_naturality_left _ _:=hom_ext fun _ => braiding_naturality_left ..
 hexagon_forward _ _ _:=hom_ext fun _ => hexagon_forward ..
 hexagon_reverse _ _ _:=hom_ext fun _ => hexagon_reverse ..
open SymmetricCategory in
instance:SymmetricCategory (Fam A u) where
 symmetry _ _:=hom_ext fun _ => symmetry ..
open MonoidalPreadditive in
instance:MonoidalPreadditive (Fam A u) :=
 { whiskerLeft_zero:=hom_ext fun _ => whiskerLeft_zero
 , zero_whiskerRight:=hom_ext fun _ => zero_whiskerRight
 , whiskerLeft_add _ _:=hom_ext fun _ => whiskerLeft_add ..
 , add_whiskerRight _ _:=hom_ext fun _ => add_whiskerRight .. }
@[simp] lemma unit_rep (i):(𝟙_ (Fam A u)).rep i=𝟙_ _:=rfl
@[simp] lemma tensor_rep (X Y:Fam A u) (i):
  (X ⊗ Y).rep i=X.rep i ⊗ Y.rep i:=rfl
instance (i):(ev A u i).Monoidal:=
 Functor.CoreMonoidal.toMonoidal
  { εIso:=Iso.refl _
    μIso _ _:=Iso.refl _
    μIso_hom_natural_left:=by intros; simp; rfl
    μIso_hom_natural_right:=by intros; simp; rfl
    associativity:=by intros; simp; rfl
    left_unitality:=by intros; simp; rfl
    right_unitality:=by intros; simp; rfl }
open Functor.LaxMonoidal
lemma ev_ε (i):ε (ev A u i)=𝟙 _:=rfl
lemma ev_μ (i) (X Y:Fam A u):μ (ev A u i) X Y=𝟙 _:=rfl
instance (i):(ev A u i).Braided where
 braided:=by intros; simp only [ev_μ,Category.id_comp,Category.comp_id]; rfl
@[simp] lemma whiskerLeft_rep (X:Fam A u) (g:Y ⟶ Z) (i):
  (X ◁ g).rep i=X.rep i ◁ g.rep i:=rfl
@[simp] lemma whiskerRight_rep (f:X ⟶ Y) (Z:Fam A u) (i):
  (f ▷ Z).rep i=f.rep i ▷ Z.rep i:=rfl
@[simp] lemma tensorHom_rep {T:Fam A u} (f:X ⟶ Y) (g:Z ⟶ T) (i):
  (f ⊗ₘ g).rep i=f.rep i ⊗ₘ g.rep i:=rfl
@[simp] lemma associator_hom_rep (X Y Z:Fam A u) (i):
  (α_ X Y Z).hom.rep i=(α_ (X.rep i) (Y.rep i) (Z.rep i)).hom:=rfl
@[simp] lemma associator_inv_rep (X Y Z:Fam A u) (i):
  (α_ X Y Z).inv.rep i=(α_ (X.rep i) (Y.rep i) (Z.rep i)).inv:=rfl
@[simp] lemma braiding_hom_rep (X Y:Fam A u) (i):
  (β_ X Y).hom.rep i=(β_ (X.rep i) (Y.rep i)).hom:=rfl
@[simp] lemma braiding_inv_rep (X Y:Fam A u) (i):
  (β_ X Y).inv.rep i=(β_ (X.rep i) (Y.rep i)).inv:=rfl
@[simp] lemma leftUnitor_hom_rep (X:Fam A u) (i):
  (λ_ X).hom.rep i=(λ_ (X.rep i)).hom:=rfl
@[simp] lemma leftUnitor_inv_rep (X:Fam A u) (i):
  (λ_ X).inv.rep i=(λ_ (X.rep i)).inv:=rfl
@[simp] lemma rightUnitor_hom_rep (X:Fam A u) (i):
  (ρ_ X).hom.rep i=(ρ_ (X.rep i)).hom:=rfl
@[simp] lemma rightUnitor_inv_rep (X:Fam A u) (i):
  (ρ_ X).inv.rep i=(ρ_ (X.rep i)).inv:=rfl
end Fam
end CurveBSD.BSD.H.Bundles.ALimit
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Presentation
open scoped ZeroObject
variable {C:Type u} [SmallCategory C] [Abelian C]
  (j:Interval s ⥤ C) [PreservesFiniteLimits j] [j.Additive] [j.Full] [j.Faithful]
  (pr : ∀ A,Projective (j.obj A))
  (gen : ∀ X, ∃ (A:Interval s) (p:j.obj A ⟶ X),Epi p)
  (η:C ⥤ G) [PreservesFiniteLimits η] [PreservesFiniteColimits η]
  (point:Interval.generic s ≅ j ⋙ η)
include pr gen in
private lemma euler:Euler j Interval.d where
 full:=inferInstance
 faithful:=inferInstance
 additive:=inferInstance
 leftExact:=inferInstance
 projective:=pr
 generate:=gen
 iso:=Interval.d_iso
 add:=Interval.d_biprod
section
variable {j} (L:Euler j Interval.d)
section
omit [PreservesFiniteLimits j] [j.Additive] [j.Full] [j.Faithful]
private lemma val_iso_aux {X Y Z:C} (e:X ≅ Y) (h:IsZero Z):
  L.value Y=L.value X+L.value Z:=by
 let S:ShortComplex C := .mk e.hom (0:Y ⟶ Z) comp_zero
 have b:S.Splitting:=
  .mk e.inv 0 e.hom_inv_id (h.eq_of_src _ _) (by
   change e.inv ≫ e.hom+(0:Y ⟶ Z) ≫ 0=_
   rw [zero_comp,add_zero,e.inv_hom_id])
 exact L.value_exact b.shortExact
private lemma val_zero {X:C} (h:IsZero X):L.value X=0:=by
 simpa only [left_eq_add] using val_iso_aux L (Iso.refl X) h
private lemma val_iso {X Y:C} (e:X ≅ Y):L.value X=L.value Y:=by
 rw [val_iso_aux L e (isZero_zero _),val_zero L (isZero_zero _),add_zero]
private lemma val_epi {X Y:C} (p:X ⟶ Y) [Epi p]:
  L.value Y=L.value X-L.value (kernel p):=by
 apply eq_sub_of_add_eq'
 let S:ShortComplex C := .mk _ _ (kernel.condition p)
 have h:S.ShortExact:={
  mono_f:=inferInstanceAs (Mono (kernel.ι p))
  epi_g:=inferInstanceAs (Epi p)
  exact:=S.exact_of_f_is_kernel (kernelIsKernel p) }
 exact (L.value_exact h).symm
end
omit [Length G] [PreservesFiniteColimits η] in
private lemma η_epi_ker {X Y:C} (p:X ⟶ Y) (h:IsZero (η.obj Y)):
  Epi (η.map (kernel.ι p)):=by
 rw [← kernelComparison_comp_ι]
 have:Epi (kernel.ι (η.map p)):=by
  exact epi_of_epi_fac (kernel.lift_ι _ (𝟙 _) (h.eq_of_tgt ..))
 infer_instance
include point
omit [j.Faithful] in
private lemma val_nonneg (X:C) (hX:IsZero (η.obj X)):0≤L.value X:=by
 obtain ⟨B,p,ep⟩:=L.generate X
 obtain ⟨A,q,eq'⟩:=L.generate (kernel p)
 obtain ⟨f,hf⟩:=j.map_surjective (q ≫ kernel.ι p)
 have he:Epi ((Interval.generic s).map f):=by
  have:=η_epi_ker η p hX
  have:Epi ((j ⋙ η).map f):=by
   change Epi (η.map (j.map f))
   rw [hf,η.map_comp]
   infer_instance
  exact epi_of_epi_fac (point.inv.naturality f).symm
 let i:j.obj (kernel f) ≅ kernel q:=
  PreservesKernel.iso j f ≪≫
  kernel.mapIso _ (q ≫ kernel.ι p) (Iso.refl _) (Iso.refl _) (by simp [hf]) ≪≫
  kernelCompMono _ _
 rw [val_epi L p,val_epi L q, ← val_iso L i,
  L.value_obj,L.value_obj,L.value_obj]
 exact sub_nonneg.mpr (Interval.split_nonneg f he)
private def weight:Len C Weight where
 toFun X:=toLex (len (η.obj X),L.value X)
 zero' h:=by rw [len_of_isZero (η.map_isZero h),val_zero L h]; rfl
 iso' e:=by rw [len_iso (η.mapIso e),val_iso L e]
 exact' {S} h:=by
  have a:len (η.obj S.X₂)=len (η.obj S.X₁)+len (η.obj S.X₃):=
   ((Length.std G).precomp η).exact' h
  rw [a,L.value_exact h]; rfl
 nonneg' X:=by
  rw [Prod.Lex.le_iff]
  rcases (len_nonneg (η.obj X)).lt_or_eq with h|h
  · exact .inl h
  · exact .inr ⟨h,val_nonneg η point L X (len_eq_zero.mp h.symm)⟩
end
open Localization.Construction
section
variable {j} {η} {point}
  (W:Len C Weight)
  (wr : ∀ X,rankPart (W X)=len (η.obj X))
  (wd : ∀ A,degreePart (W (j.obj A))=A.d)
include wr in
private lemma inverts:W.null.isoModSerre.IsInvertedBy η:=by
 refine Serre.inverts_of_kills _ _ fun X (h:W X=0) => len_eq_zero.mp ?_
 rw [← wr,h]; rfl
include point gen wr wd in
omit [j.Additive] [j.Faithful] in
private lemma exists_seed_aux:Nonempty (Seed s):=by
 refine ⟨{
  C₀:=_
  j₀:=j ⋙ (W.null.isoModSerre.Q)
  η₀:=lift η (inverts W wr)
  left_j₀:=comp_preservesFiniteLimits ..
  weight₀:=W.quotient (W.null) (fun _ => id)
  faithful₀:=W.quotient_null_faithful
  point:=point ≪≫ eqToIso (by
   change j ⋙ η=j ⋙ (W.null.isoModSerre.Q) ⋙ lift η (inverts W wr)
   rw [fac])
  span₀ := ?_
  rank₀:=fun X => by
   induction X using Serre.ind (W.null) with
   | obj X => exact wr X
  degree₀:=wd
 }⟩
 intro X A f
 induction X using Serre.ind (W.null) with
 | obj X =>
   change (W.null.isoModSerre.Q).obj X ⟶ (W.null.isoModSerre.Q).obj (j.obj A) at f
   obtain ⟨Z,t,g,ht,hg⟩:=Serre.exists_roof (W.null) f
   obtain ⟨B,p,hp⟩:=gen Z
   obtain ⟨h,hh⟩:=j.map_surjective (p ≫ g)
   have:=W.null.isoModSerre.Q_inverts t ht
   refine ⟨B,(W.null.isoModSerre.Q).map p ≫ (W.null.isoModSerre.Q).map t,h,
    inferInstanceAs (Epi ((W.null.isoModSerre.Q).map p ≫ (W.null.isoModSerre.Q).map t)), ?_⟩
   change ((W.null.isoModSerre.Q).map p ≫ (W.null.isoModSerre.Q).map t) ≫ f=(W.null.isoModSerre.Q).map (j.map h)
   rw [hh,Category.assoc,hg,Functor.map_comp]
end
include point pr gen in
private lemma exists_seed:Nonempty (Seed s):=
 let L:=euler j pr gen
 exists_seed_aux (point:=point) gen (weight η point L)
  (fun _ => rfl) (fun A => L.value_obj A)
end Presentation
variable (s)
lemma seed_exists:Nonempty (Seed s):=
 Presentation.exists_seed
  (FP.y (Interval s))
  (fun _ => inferInstance)
  (fun X => ⟨_,FP.π X,inferInstance⟩)
  (FP.extend (Interval.generic s))
  (FP.extendIso _).symm
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open SharedCat CategoryTheory CategoryTheory Limits Filter Topology
variable {I:Type u}
section
variable {R:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
 [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
 {D:Decoration R} {X Y:R}
section Sum
variable {G:Type u} [SmallCategory G] [Abelian G] [Length G]
  {F:R ⥤ G} [F.Additive]
lemma Scheme.degree_le_sum (s:Scheme D F) (x:D.Mark X) (y:D.Mark Y)
  (S:Subobject (F.obj (X ⊞ Y))):
  s.degree (D.add x y) S ≤
   s.degree x (S.pull (F.map biprod.inl))+s.degree y (S.push (F.map biprod.snd)):=by
 let b:=(BinSum.std X Y).image F
 have h₁:
   sumCut F (S.pull (F.map biprod.inl)) (⊥:Subobject (F.obj Y)) =
   sumCut F ⊤ ⊥⊓S:=by
  simp only [sumCut,Subobject.push_bot,sup_bot_eq,Subobject.push_pull,
   Subobject.push_top]
 have h₂:
   sumCut F (⊤:Subobject (F.obj X)) (S.push (F.map biprod.snd)) =
   sumCut F ⊤ ⊥⊔S:=by
  change b.subobj ⊤ (S.push b.snd)=b.subobj ⊤ ⊥⊔S
  simp only [BinSum.subobj_eq_pull,Subobject.pull_top,top_inf_eq,Subobject.pull_push,
   Subobject.pull_bot]
 have h:=(s.degree (D.add x y)).supermodular (sumCut F ⊤ ⊥) S
 rw [← h₁, ← h₂,s.sum,s.sum,s.sum,Degree.bot,add_zero,add_zero, add_left_comm _ ((s.degree x) ⊤)] at h

 exact (WithBot.add_le_add_iff_left (s.degree x).top).mp h
end Sum
variable {C:I → Type u} [∀ i,SmallCategory (C i)] [∀ i,Abelian (C i)]
  [∀ i,Length (C i)] {U:Ultra C} {F : ∀ i,R ⥤ C i}
  (hF:U.Lands F)
omit [∀ i,Length (C i)] [SymmetricCategory R] [MonoidalPreadditive R]
 [MonoidalCategory R] in
lemma sumCut_into (A : ∀ i,Subobject ((F i).obj X)) (B : ∀ i,Subobject ((F i).obj Y)):
  U.cut ((U.into F hF).obj (X ⊞ Y)) (fun i => sumCut (F i) (A i) (B i)) =
  sumCut (U.into F hF)
   (U.cut ((U.into F hF).obj X) A)
   (U.cut ((U.into F hF).obj Y) B):=by
 rw [sumCut,Ultra.into_map,Ultra.into_map, ← Ultra.cut_push, ← Ultra.cut_push,
  ← Ultra.cut_sup]
 rfl
namespace Scheme
variable [∀ i,(F i).Additive] (s : ∀ i,Scheme D (F i))
private lemma relaxed_sum {w:I → ℝ} {x:D.Mark X} {y:D.Mark Y}
  {a b c}
  (ha:Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) a)
  (hb:Relaxed w ((U.into F hF).obj Y) (fun i => (s i).degree y) b)
  (hc:Relaxed w ((U.into F hF).obj (X ⊞ Y)) (fun i => (s i).degree (D.add x y)) c)
  (A B):
  c (sumCut (U.into F hF) A B)=a A+b B:=by
 apply le_antisymm
 · by_cases h:c (sumCut (U.into F hF) A B)=⊥
   · exact h ▸ bot_le
   have hr:c.Rat (sumCut (U.into F hF) A B):=h
   obtain ⟨S,e,rat,k⟩:=hc.recover hr
   let T (i):=(S i).pull ((F i).map biprod.inl)
   let V (i):=(S i).push ((F i).map biprod.snd)
   let frame:=(BinSum.std X Y).image (U.into F hF)
   have et:U.cut ((U.into F hF).obj X) T=A:=by
    refine (U.cut_pull ((U.into F hF).obj X) ((U.into F hF).obj (X ⊞ Y))
     (fun i => (F i).map biprod.inl) S).trans ?_
    rw [e]
    exact frame.pull_inl A B
   have ev:U.cut ((U.into F hF).obj Y) V=B:=by
    refine (U.cut_push ((U.into F hF).obj (X ⊞ Y)) ((U.into F hF).obj Y)
     (fun i => (F i).map biprod.snd) S).trans ?_
    rw [e]
    exact frame.push_snd A B
   have hi : ∀ᶠ i in U.u,
     ((s i).degree x).Rat (T i)∧((s i).degree y).Rat (V i) ∧
     ((s i).degree (D.add x y)).val (S i) ≤
      ((s i).degree x).val (T i)+((s i).degree y).val (V i):=by
    filter_upwards [rat] with i hi
    have hz:_≤(s i).degree x (T i)+(s i).degree y (V i):=
     (s i).degree_le_sum x y (S i)
    have hn:=WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot hi hz)
    refine ⟨hn.1,hn.2, ?_⟩
    rw [← WithBot.coe_le_coe,WithBot.coe_add,hi.coe,Degree.Rat.coe hn.1,Degree.Rat.coe hn.2]
    exact hz
   have ka:=ha.below (hi.mono fun _ => And.left)
   have kb:=hb.below (hi.mono fun _ hi => hi.2.1)
   rw [et] at ka
   rw [ev] at kb
   rw [← hr.coe]
   refine (ka.add kb).le k ?_
   filter_upwards [hi,ha.scaled] with i hi wi
   simpa only [mul_add] using mul_le_mul_of_nonneg_left hi.2.2 wi.1
 · by_cases ka:a A=⊥
   · simp [ka]
   by_cases kb:b B=⊥
   · simp [kb]
   have ra:a.Rat A:=ka
   have rb:b.Rat B:=kb
   obtain ⟨T,rfl,hr,k⟩:=ha.recover ra
   obtain ⟨V,rfl,hr',k'⟩:=hb.recover rb
   rw [← ra.coe, ← rb.coe, ← WithBot.coe_add, ← sumCut_into]
   refine hc.le _ (k.add k') ?_
   filter_upwards [hr,hr'] with i ri ri'
   have hz:=(s i).sum x y (T i) (V i)
   rw [← ri.coe, ← ri'.coe, ← WithBot.coe_add] at hz
   have hr:=Degree.rat_of_le hz.ge
   refine ⟨hr, ?_⟩
   have e:=WithBot.coe_eq_coe.mp (hr.coe.trans hz)
   rw [e,mul_add]
private lemma relaxed_le {w:I → ℝ} {x:D.Mark X} {y:D.Mark Y} (f:X ⟶ Y)
  {a b}
  (ha:Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) a)
  (hb:Relaxed w ((U.into F hF).obj Y) (fun i => (s i).degree y) b)
  (hf : ∀ i S,(s i).degree y (S.push ((F i).map f))=(s i).degree x S)
  (A):a A≤b (A.push ((U.into F hF).map f)):=by
 by_cases h:a A=⊥
 · exact h ▸ bot_le
 have hr:a.Rat A:=h
 obtain ⟨S,rfl,rat,k⟩:=ha.recover hr
 rw [← hr.coe,Ultra.into_map, ← Ultra.cut_push]
 refine hb.le _ k ?_
 filter_upwards [rat] with i hi
 have eq:=(hf i (S i)).trans hi.coe.symm
 have hr':=Degree.rat_of_le eq.ge
 exact ⟨hr',by rw [WithBot.coe_eq_coe.mp (hr'.coe.trans eq)]⟩
lemma exists_relaxed [CountablyIncomplete U.u]
    {w:I → ℝ} (hw:U.ScaledBy w)
    (ht : ∀ {X} (x:D.Mark X),SlopeUI U.u w (fun i => (s i).degree x)):
    ∃ t:Scheme D (U.into F hF), ∀ {X} (x:D.Mark X),
      Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) (t.degree x):=by
  choose d hd using fun X (x:D.Mark X) =>
    Bundles.exists_relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) hw (ht x)
  refine ⟨{ degree:=fun x => d _ x
            sum:=fun x y => relaxed_sum hF s (hd _ x) (hd _ y) (hd _ (D.add x y))
            invariant := ?_ },fun x => hd _ x⟩
  intros X Y x y e he A
  refine le_antisymm ?_ (relaxed_le hF s _ (hd _ x) (hd _ y)
    (fun i => (s i).invariant he) _)
  have k:=relaxed_le hF s e.inv (hd _ y) (hd _ x)
    (by
      intro i S
      rw [← (s i).invariant he, ← Subobject.push_comp, ← Functor.map_comp,e.inv_hom_id,
        CategoryTheory.Functor.map_id,Subobject.push_id])
    (A.push ((U.into F hF).map e.hom))
  rwa [← Subobject.push_comp, ← Functor.map_comp,e.hom_inv_id,CategoryTheory.Functor.map_id,
    Subobject.push_id] at k
end Scheme
end
namespace Cyl
open MonoidalCategory
variable {R:Type u} [SmallCategory R] [MonoidalCategory R] {X Y:R}
variable {C:I → Type u} [∀ i,SmallCategory (C i)] [∀ i,Abelian (C i)]
  {U:Ultra C} {F : ∀ i,R ⥤ C i}
  (hF:U.Lands F) (c : ∀ i,Cyl (F i))
structure IsUltra (c : ∀ i,Cyl (F i)) (z:Cyl (U.into F hF)):Prop where
 left {X:R} (Y:R) (S : ∀ i,Subobject ((F i).obj X)):
  z.left Y (U.cut ((U.into F hF).obj X) S) =
   U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))
lemma IsUltra.right [SymmetricCategory R] {hF:U.Lands F} {c z}
  (h:IsUltra hF c z) (X:R) (S : ∀ i,Subobject ((F i).obj Y)):
  z.right X (U.cut ((U.into F hF).obj Y) S) =
   U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).right X (S i)):=by
 rw [Cyl.right,h.left,Ultra.into_map, ← Ultra.cut_push]
 rfl
private lemma exists_of_left
  (l : ∀ X Y:R,Subobject ((U.into F hF).obj X) →
   Subobject ((U.into F hF).obj (X ⊗ Y)))
  (hl : ∀ X Y (S : ∀ i,Subobject ((F i).obj X)),
   l X Y (U.cut ((U.into F hF).obj X) S) =
    U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))):
  ∃ z,IsUltra hF c z:=by
 refine ⟨{
  left:=fun Y => l _ Y
  left_bot := ?_
  left_top := ?_
  left_inf := ?_
  left_sup := ?_
  left_maps := ?_
  left_unit := ?_
  left_assoc := ?_ },⟨fun Y => hl _ Y⟩⟩
 · intro X Y
   simpa only [Ultra.cut_bot,left_bot] using hl X Y (fun _ => ⊥)
 · intro X Y
   simpa only [Ultra.cut_top,left_top] using hl X Y (fun _ => ⊤)
 · intro X Y a b
   obtain ⟨S,rfl⟩:=U.cut_surjective _ a
   obtain ⟨T,rfl⟩:=U.cut_surjective _ b
   rw [← Ultra.cut_inf,hl,hl,hl, ← Ultra.cut_inf]
   exact congrArg _ (funext fun i => (c i).left_inf Y (S i) (T i))
 · intro X Y a b
   obtain ⟨S,rfl⟩:=U.cut_surjective _ a
   obtain ⟨T,rfl⟩:=U.cut_surjective _ b
   rw [← Ultra.cut_sup,hl,hl,hl, ← Ultra.cut_sup]
   exact congrArg _ (funext fun i => (c i).left_sup Y (S i) (T i))
 · intro X Y X' Y' f g a b hab
   obtain ⟨S,rfl⟩:=U.cut_surjective _ a
   obtain ⟨T,hT⟩:=U.cut_surjective _ b
   let T' (i):=(S i).push ((F i).map f)⊔T i
   have e:U.cut ((U.into F hF).obj X') T'=b:=by
    unfold T'
    rw [Ultra.cut_sup,hT]
    exact congrArg (· ⊔ b) (U.cut_push ((U.into F hF).obj X) ((U.into F hF).obj X')
     (fun i => (F i).map f) S) |>.trans (sup_eq_right.mpr hab)
   rw [← e,hl,hl,Subobject.MapsTo,Ultra.into_map, ← Ultra.cut_push]
   exact U.cut_le _ (.of_forall fun i =>
    ((c i).left_maps g (show Subobject.MapsTo ((F i).map f) (S i) (T' i)
     from le_sup_left)).push_le)
 · intro X a
   obtain ⟨S,rfl⟩:=U.cut_surjective _ a
   rw [hl,Ultra.into_map, ← Ultra.cut_push]
   exact congrArg _ (funext fun i => (c i).left_unit (S i))
 · intro X Y Z a
   obtain ⟨S,rfl⟩:=U.cut_surjective _ a
   rw [hl,hl,hl,Ultra.into_map, ← Ultra.cut_push]
   exact congrArg _ (funext fun i => (c i).left_assoc Y Z (S i))
lemma exists_ultra [∀ i,Length (C i)]
  {w:I → ℝ} (hw:U.ScaledBy w)
  (r:R → ℝ)
  (hc : ∀ i {X} (Y:R) (S:Subobject ((F i).obj X)),
   size ((c i).left Y S)=size S*r Y):
  ∃ z,IsUltra hF c z ∧
   (∀ {X} (Y:R) (A:Subobject ((U.into F hF).obj X)),
    size (z.left Y A)=size A*r Y):=by
 let q (X):=U.cut ((U.into F hF).obj X)
 let k (X Y) (S : ∀ i,Subobject ((F i).obj X)):=
  q (X ⊗ Y) (fun i => (c i).left Y (S i))
 have hs (X Y S):size (k X Y S)=size (q X S)*r Y:=by
  refine tendsto_nhds_unique
   (hw.tendsto_size ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))) ?_
  exact ((hw.tendsto_size ((U.into F hF).obj X) S).mul_const (r Y)).congr fun i => by
   rw [hc,mul_assoc]
 have hd (X Y S T):dist (k X Y S) (k X Y T) =
   dist (q X S) (q X T)*r Y:=by
  refine tendsto_nhds_unique
   (hw.tendsto_dist ((U.into F hF).obj (X ⊗ Y))
    (fun i => (c i).left Y (S i)) (fun i => (c i).left Y (T i))) ?_
  exact ((hw.tendsto_dist ((U.into F hF).obj X) S T).mul_const (r Y)).congr fun i => by
   rw [LengthLattice.dist_eq,LengthLattice.dist_eq, ← left_sup, ← left_inf,hc,hc,
    mul_assoc,sub_mul]
 choose t ht using show ∀ X A, ∃ S,q X S=A from fun X => U.cut_surjective _
 obtain ⟨z,hz⟩:=exists_of_left hF c (fun X Y A => k X Y (t X A)) (by
  intro X Y S
  change k X Y (t X (q X S))=k X Y S
  rw [← dist_eq_zero,hd,ht,dist_self,zero_mul])
 refine ⟨z,hz, ?_⟩
 intro X Y A
 obtain ⟨S,rfl⟩:=U.cut_surjective _ A
 rw [hz.left]
 exact hs X Y S
end Cyl
end CurveBSD.BSD.H.Bundles
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y:Sch R} {G H G' H':GS R} {C D:Ctx X}
variable {f:R →+* S} {g:R →+* T} {p q:X.Arg}
open GS.Var
structure Panel (G H:GS R) where
 line:LineBundle (G.space.prod H.space)
 E {S:Type} [CommRing S] (f:R →+* S):Type
 [action {S:Type} [CommRing S] {f:R →+* S}:MulAction Sˣ (E f)]
 fst {S:Type} [CommRing S] {f:R →+* S}:E f → G.pt f
 snd {S:Type} [CommRing S] {f:R →+* S}:E f → H.pt f
 map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g):
  E f → E g
 frame {S:Type} [CommRing S] {f:R →+* S}:E f ≃ line.Total f
 point_frame {S:Type} [CommRing S] {f:R →+* S} (x:E f):(frame x).point=(fst x,snd x)
 frame_smul {S:Type} [CommRing S] {f:R →+* S} (r:Sˣ) (x:E f):frame (r•x)=r•frame x
 frame_map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) (x):
  frame (map i h x)=line.mapTotal i h (frame x)
noncomputable instance projection486L39p1:BsdAux.TypeOf (@Panel.action) := @Panel.action
abbrev Biext.panel (P:Biext G H):Panel G H where
 line:=P.line
 E f:=(P.obj f).E
 fst:=(P.obj _).fst
 snd:=(P.obj _).snd
 map:=P.map
 frame:=P.frame
 point_frame:=P.point_frame
 frame_smul:=P.frame_smul
 frame_map:=P.frame_map
namespace Panel
abbrev canonical (L:LineBundle (G.space.prod H.space)):Panel G H where
 line:=L
 E:=L.Total
 fst x:=x.point.1
 snd x:=x.point.2
 map:=L.mapTotal
 frame:=Equiv.refl _
 point_frame _:=rfl
 frame_smul _ _:=rfl
 frame_map _ _ _:=rfl
variable (P:Panel G H)
open Biext.Exchange in
abbrev flip:Panel H G where
 line:=P.line.pull (swap ..)
 E:=P.E
 fst:=P.snd
 snd:=P.fst
 map:=P.map
 frame:=P.frame.trans (equivalence P.line)
 point_frame x:=congrArg Prod.swap (P.point_frame x)
 frame_smul r x:=congrArg (equivalence P.line) (P.frame_smul r x)
 frame_map i h x:=congrArg (equivalence P.line) (P.frame_map i h x)
abbrev fiber (a:G.pt f) (b:H.pt f):=P.line.fiber (f:=f) (a,b)
def enc (a:G.pt f) (b:H.pt f) (u:(P.fiber a b).Frame):P.E f:=
 P.frame.symm ⟨_,u⟩
variable (a:G.pt f) (b:H.pt f)
@[simp] lemma frame_enc (u):P.frame (P.enc a b u)=⟨_,u⟩:=
 P.frame.apply_symm_apply _
lemma enc_injective:Function.Injective (P.enc a b):=by
 intro u v h
 have:=congrArg P.frame h
 rw [frame_enc,frame_enc] at this
 exact (LineBundle.TotalRaw.mk.inj this).2.eq
@[simp] lemma fst_enc (u):P.fst (P.enc a b u)=a:=
 congrArg Prod.fst (show (_,_)=(a,b) by rw [← P.point_frame,frame_enc])
@[simp] lemma snd_enc (u):P.snd (P.enc a b u)=b:=
 congrArg Prod.snd (show (_,_)=(a,b) by rw [← P.point_frame,frame_enc])
lemma enc_smul (u) (r:Sˣ):P.enc a b (r•u)=r•P.enc a b u:=
 P.frame.injective (by rw [frame_smul,frame_enc,frame_enc]; rfl)
lemma map_enc {a':G.pt g} {b':H.pt g} (u) (i:S →+* T) (h:i.comp f=g)
  (e:(G.space.prod H.space).map i h (a,b)=(a',b')):
  P.map i h (P.enc a b u)=P.enc a' b' ((P.line.map i h e).frame u):=by
 apply P.frame.injective
 rw [frame_map,frame_enc,frame_enc]
 exact (LineBundle.Total.mapTo_eq _ i h e).symm
lemma induction {M:P.E f → Prop}
  (step : ∀ a b u,M (P.enc a b u)) (x:P.E f):M x:=by
 obtain ⟨⟨⟨a,b⟩,u⟩,rfl⟩:=P.frame.symm.surjective x
 exact step a b u
variable {a b}
lemma decode (x:P.E f) (ha:P.fst x=a) (hb:P.snd x=b):
  ∃ u,P.enc a b u=x:=by
 induction x using P.induction with
 | _ c d u =>
   rw [fst_enc] at ha
   rw [snd_enc] at hb
   subst a b
   exact ⟨_,rfl⟩
@[simp] lemma fst_smul (r:Sˣ) (x:P.E f):P.fst (r•x)=P.fst x:=by
 induction x using P.induction
 rw [← enc_smul,fst_enc,fst_enc]
@[simp] lemma snd_smul (r:Sˣ) (x:P.E f):P.snd (r•x)=P.snd x:=
 P.flip.fst_smul r x
@[simp] lemma fst_map (i:S →+* T) (h:i.comp f=g) (x):
  P.fst (P.map i h x)=G.map i h (P.fst x):=by
 induction x using P.induction
 rw [P.map_enc _ _ _ _ _ rfl,fst_enc,fst_enc]
@[simp] lemma snd_map (i:S →+* T) (h:i.comp f=g) (x):
  P.snd (P.map i h x)=H.map i h (P.snd x):=
 P.flip.fst_map i h x
lemma smul_injective (x:P.E f):Function.Injective (fun r:Sˣ => r•x):=by
 induction x using P.induction with
 | _ a b u =>
   intro r s e
   beta_reduce at e
   rw [← enc_smul,← enc_smul] at e
   exact u.smul_injective (P.enc_injective a b e)
lemma exists_smul {x y:P.E f} (ha:P.fst x=P.fst y) (hb:P.snd x=P.snd y):
  ∃ r:Sˣ,r•y=x:=by
 induction y using P.induction with
 | _ a b u =>
   rw [fst_enc] at ha
   rw [snd_enc] at hb
   obtain ⟨v,rfl⟩:=P.decode x ha hb
   exact ⟨v.ratio u,by rw [← enc_smul,LineMod.Frame.ratio_smul]⟩
variable (a:G.Var X) (b:H.Var X)
abbrev onPair:LineBundle X:=P.line.pull (pair a b)
structure Token (C:Ctx X) (a:G.Var X) (b:H.Var X) where
 val {p:X.Arg}:C p → P.E p.ι
 fst {p:X.Arg} (s:C p):P.fst (val s)=a.app _ p.x
 snd {p:X.Arg} (s:C p):P.snd (val s)=b.app _ p.x
 naturality {p q:X.Arg} (i:p ⟶ q) (s:C p):
  P.map i.φ i.base.w (val s)=val (C.map i s)
abbrev encode (p:X.Arg):((P.onPair a b).modAt p).Frame → P.E p.ι:=
 P.enc (a.app _ p.x) (b.app _ p.x)
lemma encode_smul (r:pˣ) (v):
  P.encode a b p (r•v)=r•P.encode a b p v:=
 P.enc_smul ..
lemma encode_map (i:p ⟶ q) (v):
  P.encode a b q (((P.onPair a b).transport i).frame v) =
   P.map i.φ i.base.w (P.encode a b p v):=
 (P.map_enc _ _ _ _ _ (Sch.Arg.naturality (pair a b) i)).symm
abbrev ctx:Ctx X where
 obj p:={x:P.E p.ι // P.fst x=a.app _ p.x∧P.snd x=b.app _ p.x}
 map i x:=⟨P.map i.φ i.base.w x.val,
  by rw [fst_map,x.2.1]; exact Sch.Arg.naturality a.mor i,
  by rw [snd_map,x.2.2]; exact Sch.Arg.naturality b.mor i⟩
 map_id x:=Subtype.ext (P.frame.injective
  ((P.frame_map _ _ _).trans (LineBundle.mapTotal_id _)))
 map_map i j x:=by
  refine Subtype.ext (P.frame.injective ?_)
  change P.frame (P.map _ _ (P.map _ _ _))=P.frame (P.map _ _ _)
  rw [frame_map,frame_map,frame_map,LineBundle.mapTotal_mapTotal]
  rfl
 cover p:=by
  obtain ⟨q,i,h,⟨v⟩⟩:=(P.onPair a b).frameCtx.cover p
  exact ⟨q,i,h,⟨P.encode a b q v,P.fst_enc ..,P.snd_enc ..⟩⟩
def taut:P.Token (P.ctx a b) a b where
 val s:=s.val
 fst s:=s.2.1
 snd s:=s.2.2
 naturality _ _:=rfl
def token (v:C.Recipe (P.onPair a b)):P.Token C a b where
 val s:=P.encode a b _ (v.app s)
 fst _:=P.fst_enc ..
 snd _:=P.snd_enc ..
 naturality _ _:=by rw [← encode_map,v.naturality]
namespace Token
variable {P a b}
lemma ext {x y:P.Token C a b}
  (h : ∀ (p:X.Arg) (s:C p),x.val s=y.val s):x=y:=by
 cases x; cases y; congr; funext; apply h
variable (x:P.Token C a b)
def restrict (f:D ⟶ C):P.Token D a b where
 val s:=x.val (f.app s)
 fst s:=x.fst _
 snd s:=x.snd _
 naturality _ _:=by rw [x.naturality,f.naturality]
def flip:P.flip.Token C b a where
 val:=x.val
 fst:=x.snd
 snd:=x.fst
 naturality:=x.naturality
def pull (u:Y ⟶ X):
  P.Token (C.pull u) (precomp u a) (precomp u b) where
 val:=x.val
 fst:=x.fst
 snd:=x.snd
 naturality i:=x.naturality (i.push u)
lemma decode : ∃ v:C.Recipe (P.onPair a b),
  ∀ (p:X.Arg) (s:C p),P.encode a b p (v.app s)=x.val s:=by
 have h (p:X.Arg) (s:C p) : ∃ u,P.encode a b p u=x.val s:=
  P.decode _ (x.fst s) (x.snd s)
 choose u hu using h
 refine ⟨⟨u _,fun {p q} i s => ?_⟩,hu⟩
 have:Function.Injective (P.encode a b q):=P.enc_injective ..
 apply this
 rw [encode_map,hu,hu,x.naturality]
def recipe:C.Recipe (P.onPair a b):=x.decode.choose
lemma recipe_val (s:C p):P.encode a b p (x.recipe.app s)=x.val s:=
 x.decode.choose_spec _ s
@[simp] lemma token_recipe:P.token a b x.recipe=x:=
 ext fun _ s => x.recipe_val s
@[simp] lemma recipe_token (v:C.Recipe (P.onPair a b)):
  (P.token a b v).recipe=v:=
 Ctx.Recipe.ext fun _ s => P.enc_injective _ _ ((P.token a b v).recipe_val s)
def weight:C.Code:=x.recipe.weight
@[simp] lemma weight_token (v:C.Recipe (P.onPair a b)):
  (P.token a b v).weight=v.weight:=by rw [weight,recipe_token]
lemma weight_smul (s t:C p):x.weight.app s t•x.val t=x.val s:=by
 rw [← recipe_val, ← encode_smul,weight,Ctx.Recipe.weight_smul,recipe_val]
lemma weight_eq (c:C.Code) (h : ∀ (p:X.Arg) (s t:C p),
  c.app s t•x.val t=x.val s):x.weight=c:=
 Ctx.Code.ext fun p s t => P.smul_injective _ ((x.weight_smul s t).trans (h p s t).symm)
@[simp] lemma weight_flip:x.flip.weight=x.weight:=
 weight_eq _ _ fun _ _ _ => x.weight_smul _ _
@[simp] lemma weight_restrict (f:D ⟶ C):
  (x.restrict f).weight=Ctx.Code.restrict f x.weight:=
 weight_eq _ _ fun _ _ _ => x.weight_smul _ _
@[simp] lemma weight_pull (u:Y ⟶ X):(x.pull u).weight=Ctx.Code.pull u x.weight:=
 weight_eq _ _ fun _ _ _ => x.weight_smul _ _
lemma coincide {a':G.Var X} {b':H.Var X} (y:P.Token C a' b')
  (ha:a=a') (hb:b=b') (hw:x.weight=y.weight)
  (hp:Function.Injective p.eval) (s:C p) (hs:x.val s=y.val s) (t:C q):
  x.val t=y.val t:=by
 subst a' b'
 rw [← x.recipe_val, ← y.recipe_val] at hs ⊢
 rw [x.recipe.rigid y.recipe hw p hp s (P.enc_injective _ _ hs)]
end Token
end Panel
section
variable {K:Type} [Field K]
open AlgebraicGeometry
lemma Sch.Arg.rigid_eval {X:Sch K} [UniversallyClosed X.scheme.hom]
  [AlgebraicGeometry.IsIntegral X.scheme.left]
  (p:X.Arg) [Nontrivial p]:Function.Injective p.eval:=by
 have h:IsField X.Func:=X.funcGamma.isField (isField_of_universallyClosed K X.scheme.hom)
 let:=h.toField
 exact p.eval.injective
lemma GS.rigid_eval (G:GS K) [G.IsAV] (p:G.space.Arg) [Nontrivial p]:
  Function.Injective p.eval:=
 @Sch.Arg.rigid_eval K _ G.space
  (inferInstanceAs (UniversallyClosed G.scheme.hom))
  (GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom)
  p _
end
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y:Sch R} {G H G' H':GS R} {C D:Ctx X}
variable {f:R →+* S} {g:R →+* T} {p q:X.Arg}
open GS.Var
namespace Panel
structure Join (P:Panel G H) where
 add {S:Type} [CommRing S] {f:R →+* S}:P.E f → P.E f → P.E f
 fst {S:Type} [CommRing S] {f:R →+* S} {x y:P.E f} (e:P.snd x=P.snd y):P.fst (add x y)=P.fst x+P.fst y
 snd {S:Type} [CommRing S] {f:R →+* S} {x y:P.E f} (e:P.snd x=P.snd y):P.snd (add x y)=P.snd x
 smul {S:Type} [CommRing S] {f:R →+* S} {x y:P.E f} (r s:Sˣ) (e:P.snd x=P.snd y):
  add (r•x) (s•y)=(r*s)•add x y
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) {x y:P.E f}
  (e:P.snd x=P.snd y):
  P.map i h (add x y)=add (P.map i h x) (P.map i h y)
namespace Join
variable {P:Panel G H} (J:P.Join)
variable {x y:P.E f}
lemma smul_left (r:Sˣ) (e:P.snd x=P.snd y):
  J.add (r•x) y=r•J.add x y:=by simpa using J.smul r 1 e
lemma smul_right (r:Sˣ) (e:P.snd x=P.snd y):
  J.add x (r•y)=r•J.add x y:=by simpa using J.smul 1 r e
variable {a a':G.Var X} {b:H.Var X} (x:P.Token C a b) (y:P.Token C a' b)
def token:P.Token C (a+a') b where
 val s:=J.add (x.val s) (y.val s)
 fst s:=by rw [J.fst,x.fst,y.fst]; rfl; rw [x.snd,y.snd]
 snd s:=by rw [J.snd,x.snd]; rw [x.snd,y.snd]
 naturality _ _:=by rw [J.naturality,x.naturality,y.naturality]; rw [x.snd,y.snd]
lemma token_val (s:C p):
  (J.token x y).val s=J.add (x.val s) (y.val s):=rfl
@[simp] lemma weight_token:(J.token x y).weight=x.weight*y.weight:=by
 apply Token.weight_eq
 intro p s t
 rw [Ctx.Code.mul_app,token_val,← J.smul,x.weight_smul,y.weight_smul,token_val]
 rw [x.snd,y.snd]
include J in
lemma hPrimitive:G.HPrimitive H P.line.cl:=by
 intro X a a' b
 let x:=(P.taut a b).restrict (Ctx.fst _ (P.ctx a' b))
 let y:=(P.taut a' b).restrict (Ctx.snd (P.ctx a b) _)
 exact (J.token x y).recipe.cl_eq (x.recipe.mul y.recipe)
  (by rw [Ctx.Recipe.weight_mul]; exact J.weight_token x y)
end Join
end Panel
def Biext.join (P:Biext G H):P.panel.Join where
 add:=(P.obj _).h.add
 fst:=(P.obj _).h.proj_add
 snd:=(P.obj _).h.idx_add
 smul:=(P.obj _).h_add_smul
 naturality:=P.map_h
lemma Biext.biPrimitive (P:Biext G H):G.BiPrimitive H P.line.cl:=
 ⟨P.join.hPrimitive,P.flip.join.hPrimitive⟩
namespace Panel
variable {P:Panel G H}
def Join.vtoken (V:P.flip.Join)
  {a:G.Var X} {b b':H.Var X} (x:P.Token C a b) (y:P.Token C a b'):
  P.Token C a (b+b'):=
 (V.token x.flip y.flip).flip
@[simp] lemma Join.weight_vtoken (V:P.flip.Join)
  {a:G.Var X} {b b':H.Var X} (x:P.Token C a b) (y:P.Token C a b'):
  (V.vtoken x y).weight=x.weight*y.weight:=by
 refine (V.token x.flip y.flip).weight_flip.trans ?_
 simp
structure Origin (P:Panel G H) where
 val:P.E (.id R)
 fst:P.fst val=0
 snd:P.snd val=0
def Origin.flip (u:P.Origin):P.flip.Origin:=⟨u.val,u.snd,u.fst⟩
lemma realize (P:Panel G H) (a:G.Var X) (b:H.Var X) {L:LineBundle X}
  (v:C.Recipe L) (h:L.cl=pairCls a b P.line.cl)
  (x₀:X.pt (.id R)) (s:C (.of x₀))
  (z:P.E (.id R)) (hz:P.fst z=a.app _ x₀) (kz:P.snd z=b.app _ x₀):
  ∃ t:P.Token C a b,t.weight=v.weight∧t.val (p := .of x₀) s=z:=by
 obtain ⟨e,k⟩:=P.decode z hz kz
 obtain ⟨f,d⟩:=LineBundle.Iso.exists_normalized (M:=P.onPair a b)
  h x₀ (v.app s) e
 exact ⟨P.token a b (v.map f),by simp,(congrArg (P.enc _ _) d).trans k⟩
lemma Token.eq_weight_val {a:G.Var X} {b:H.Var X} (x:P.Token C a b)
  (s t:C p) (r:pˣ) (h:x.val s=r•x.val t):
  x.weight.app s t=r:=
 P.smul_injective _ ((x.weight_smul s t).trans h)
namespace Build
open GS Rows
variable (P)
abbrev ctx:=(P.ctx (x G H) (b G H)).prod (P.ctx (y G H) (b G H))
def left:P.Token (ctx P) (x G H) (b G H):=(P.taut ..).restrict (Ctx.fst ..)
def right:P.Token (ctx P) (y G H) (b G H):=(P.taut ..).restrict (Ctx.snd ..)
variable {P} {p:(rows G H).Arg}
abbrev Output (P:Panel G H):=P.Token (ctx P) (x G H+y G H) (b G H)
abbrev arg (u v:P.E f):(rows G H).Arg:=
 .of (f:=f) (P.fst u,P.fst v,P.snd u)
def lift (u v:P.E f) (h:P.snd u=P.snd v):ctx P (arg u v):=
 (⟨u,rfl,rfl⟩,⟨v,rfl,h.symm⟩)
variable (z:Output P)
open Classical in
def add (u v:P.E f):P.E f:=
 if h:P.snd u=P.snd v then z.val (lift u v h) else u
lemma add_eq (s:ctx P p):
  add z ((left P).val s) ((right P).val s)=z.val s:=by
 rcases p with ⟨S,a,a',c⟩
 rcases s with ⟨⟨u,h,k⟩,⟨v,i,j⟩⟩
 change P.E S.ι at u v
 change P.fst u=a at h
 change P.snd u=c at k
 change P.fst v=a' at i
 change P.snd v=c at j
 subst a c a'
 change add z u v=_
 rw [add,dite_eq_left j.symm]
 rfl
lemma add_lift (u v:P.E f) (h:P.snd u=P.snd v):
  add z u v=z.val (lift u v h):=add_eq z (lift u v h)
def join (h:z.weight=(left P).weight*(right P).weight):P.Join where
 add:=add z
 fst e:=by rw [add_lift z _ _ e,z.fst]; rfl
 snd e:=by rw [add_lift z _ _ e,z.snd]; rfl
 smul:=by
  intro S _ f u v r s e
  let t:ctx P (arg u v):=
   (⟨r•u,P.fst_smul ..,P.snd_smul ..⟩,
    ⟨s•v,P.fst_smul ..,(P.snd_smul ..).trans e.symm⟩)
  refine (add_eq z t).trans ?_
  rw [add_lift z _ _ e, ← z.weight_smul t (lift u v e),h,Ctx.Code.mul_app,
   (left P).eq_weight_val _ _ r rfl,(right P).eq_weight_val _ _ s rfl]
 naturality:=by
  intro S T _ _ f g i k u v e
  subst g
  let j:=(arg u v).underHom (.of i)
  rw [add_lift z _ _ e]
  exact (z.naturality j _).trans (add_eq z _).symm
end Build
open GS GS.Rows in
lemma join_exists (h:G.HPrimitive H P.line.cl) (e:P.Origin):
  ∃ J:P.Join,J.add e.val e.val=e.val:=by
 let o:(rows G H).pt (.id R):=(0:(G.prod (G.prod H)).pt _)
 let s:Build.ctx P (.of o):=(⟨e.val,e.fst,e.snd⟩,⟨e.val,e.fst,e.snd⟩)
 obtain ⟨z,hz,kz⟩:=P.realize (x G H+y G H) (b G H)
  ((Build.left P).recipe.mul (Build.right P).recipe) (h _ _ _).symm
  o s e.val (e.fst.trans (add_zero _).symm) e.snd
 rw [Ctx.Recipe.weight_mul] at hz
 exact ⟨Build.join z hz,(Build.add_eq z s).trans kz⟩
end Panel
lemma LineBundle.ofPt_cl_zero (L:LineBundle X) (x:X.pt f):
  (X.ofPt x).pullCls L.cl=0 ↔ Nonempty (L.fiber x).Frame:=by
 constructor
 · intro h
   obtain ⟨e⟩:=(L.pull (X.ofPt x)).cl_eq_zero.mp h
   have:Nonempty (L.fiber ((X.ofPt x).app _ (Sch.specId f))).Frame:=
    ⟨LineMod.Frame.o.map (e.symm.app _)⟩
   rwa [X.ofPt_app_id] at this
 · rintro ⟨v⟩
   exact (L.trivializeOfPt x v).cl
def GS.Var.ofPt:G.pt f →+ G.Var (Sch.spec f):=
 AddMonoidHom.mk' (fun x => ofMor (G.space.ofPt x))
  (fun _ _ => ext fun _ i => map_add (G.map i.val i.prop) _ _)
namespace Panel
lemma populated (P:Panel G H) (a:G.pt f) (b:H.pt f):
  (∃ x,P.fst x=a∧P.snd x=b) ↔ pairCls (ofPt a) (ofPt b) P.line.cl=0:=by
 refine Iff.trans ?_ (P.line.ofPt_cl_zero (a,b)).symm
 constructor
 · rintro ⟨x,h,k⟩
   obtain ⟨u,_⟩:=P.decode x h k
   exact ⟨u⟩
 · rintro ⟨u⟩
   exact ⟨P.enc a b u,P.fst_enc ..,P.snd_enc ..⟩
namespace Join
variable {P:Panel G H} (J:P.Join)
lemma solve {x y:P.E f} (e:P.snd x=P.snd y):
  ∃ z,P.snd z=P.snd x∧J.add x z=y:=by
 have hx:=(P.populated (P.fst x) (P.snd x)).mp ⟨x,rfl,rfl⟩
 have hy:=(P.populated (P.fst y) (P.snd x)).mp ⟨y,rfl,e.symm⟩
 have hs:pairCls (ofPt (-P.fst x+P.fst y)) (ofPt (P.snd x)) P.line.cl=0:=by
  rw [map_add,map_neg,J.hPrimitive _ _ _,J.hPrimitive.neg_pull,hx,hy,neg_zero,add_zero]
 obtain ⟨z,h,k⟩:=(P.populated ..).mpr hs
 obtain ⟨r,t⟩:=P.exists_smul (x:=y) (y:=J.add x z)
  (by rw [J.fst k.symm,h,add_neg_cancel_left])
  (by rw [J.snd k.symm,e])
 exact ⟨r•z,by rw [P.snd_smul,k],by rw [J.smul_right _ k.symm,t]⟩
structure Laws (f:R →+* S):Prop where
 comm {x y:P.E f}:P.snd x=P.snd y → J.add x y=J.add y x
 assoc {x y z:P.E f}:P.snd x=P.snd y → P.snd y=P.snd z →
  J.add (J.add x y) z=J.add x (J.add y z)
lemma identity (h:J.Laws f) (b:H.pt f):
  ∃ e,P.snd e=b ∧ ∀ x,P.snd x=b → J.add x e=x:=by
 obtain ⟨x,-,rfl⟩:=(P.populated 0 b).mpr (by rw [map_zero,J.hPrimitive.zero_pull])
 obtain ⟨e,k,t⟩:=J.solve (x:=x) rfl
 refine ⟨e,k,fun y hy => ?_⟩
 obtain ⟨z,u,rfl⟩:=J.solve hy.symm
 rw [h.comm u.symm,h.assoc u k.symm,t]
def zero (h:J.Laws f) (b:H.pt f):=(J.identity h b).choose
lemma neg_exists (h:J.Laws f) (x:P.E f):
  ∃ y,P.snd y=P.snd x∧J.add x y=J.zero h (P.snd x):=
 J.solve (J.identity h _).choose_spec.1.symm
def side (h:J.Laws f):
  FrameGrid.Side (@Panel.snd _ _ _ _ P _ _ f) P.fst where
 add:=J.add
 zero:=J.zero h
 neg x:=(J.neg_exists h x).choose
 idx_add:=J.snd
 idx_zero b:=(J.identity h b).choose_spec.1
 idx_neg x:=(J.neg_exists h x).choose_spec.1
 assoc:=h.assoc
 comm:=h.comm
 rightIdentity x:=(J.identity h _).choose_spec.2 x rfl
 rightInverse x:=(J.neg_exists h x).choose_spec.2
 proj_add:=J.fst
def Detect (p:X.Arg):Prop:=Function.Injective p.eval
variable {a a' a'':G.Var X} {b b':H.Var X}
 (U:P.Token C a b) (V:P.Token C a' b)
 (hp:Detect p) (s:C p) (t:C q)
include hp
lemma swapVal (h:J.add (U.val s) (V.val s)=J.add (V.val s) (U.val s)):
  J.add (U.val t) (V.val t)=J.add (V.val t) (U.val t):=
 (J.token U V).coincide (J.token V U) (add_comm ..) rfl
  (by rw [J.weight_token,J.weight_token,mul_comm]) hp s h t
lemma assocVal (W:P.Token C a'' b)
  (h:J.add (J.add (U.val s) (V.val s)) (W.val s)=J.add (U.val s) (J.add (V.val s) (W.val s))):
  J.add (J.add (U.val t) (V.val t)) (W.val t)=J.add (U.val t) (J.add (V.val t) (W.val t)):=
 (J.token (J.token U V) W).coincide (J.token U (J.token V W)) (add_assoc ..) rfl
  (by simp only [Join.weight_token,mul_assoc]) hp s h t
lemma squareVal (L:P.flip.Join) (W:P.Token C a b') (Z:P.Token C a' b')
  (h:L.add (J.add (U.val s) (V.val s)) (J.add (W.val s) (Z.val s)) =
   J.add (L.add (U.val s) (W.val s)) (L.add (V.val s) (Z.val s))):
  L.add (J.add (U.val t) (V.val t)) (J.add (W.val t) (Z.val t)) =
   J.add (L.add (U.val t) (W.val t)) (L.add (V.val t) (Z.val t)):=
 (L.vtoken (J.token U V) (J.token W Z)).coincide
  (J.token (L.vtoken U W) (L.vtoken V Z)) rfl rfl
  (by simp only [Join.weight_token,Join.weight_vtoken]; exact mul_mul_mul_comm ..) hp s h t
end Join
end Panel
structure RigidDomain (R:Type) [CommRing R] where
 good:GS R → Prop
 prod {G H:GS R}:good G → good H → good (G.prod H)
 rigid {G:GS R}:good G →
  Function.Injective (Sch.Arg.of (X:=G.space) (f := .id R) (0:G.pt (.id R))).eval
def RigidDomain.av (K:Type) [Field K]:RigidDomain K where
 good G:=G.IsAV
 prod h k:=by infer_instance
 rigid h:=GS.rigid_eval _ _
lemma RigidDomain.detect (d:RigidDomain R) {U:GS R} (h:d.good U):
  Panel.Join.Detect (Sch.Arg.of (X:=U.space) (f := .id R) (0:U.pt (.id R))):=d.rigid h
namespace Panel
section Abelian
variable {K:Type} [CommRing K] {A B:GS K}
variable (d:RigidDomain K) (ha:d.good A) (hb:d.good B)
variable {P:Panel A B} (e:P.Origin)
variable (J:P.Join) (h:J.add e.val e.val=e.val)
variable {f:K →+* S}
include ha hb e
open GS.Rows in
lemma Join.comm {u v:P.E f} (huv:P.snd u=P.snd v):
  J.add u v=J.add v u:=by
 let o:(A.prod (A.prod B)).pt (.id K):=0
 let s:Build.ctx P (.of o):=(⟨e.val,e.fst,e.snd⟩,⟨e.val,e.fst,e.snd⟩)
 exact Join.swapVal (X:=(A.prod (A.prod B)).space) (p := .of o) (q:=Build.arg u v) J (Build.left P) (Build.right P)
  (d.detect (d.prod ha (d.prod ha hb))) s (Build.lift u v huv) rfl
include h
open GS.Rows in
lemma Join.assoc {u v w:P.E f}
  (huv:P.snd u=P.snd v) (hvw:P.snd v=P.snd w):
  J.add (J.add u v) w=J.add u (J.add v w):=by
 let G:=A.prod (A.prod (A.prod B))
 let a:=GS.Var.fst A (GS.rows A B)
 let c:=precomp (Sch.prodSnd A.space _) (x A B)
 let w':=precomp (Sch.prodSnd A.space _) (y A B)
 let b':=precomp (Sch.prodSnd A.space _) (b A B)
 let C:=(P.ctx a b').prod ((P.ctx c b').prod (P.ctx w' b'))
 let U:P.Token C a b':=(P.taut ..).restrict (Ctx.fst ..)
 let V:P.Token C c b':=(P.taut ..).restrict (Ctx.snd .. ≫ Ctx.fst ..)
 let W:P.Token C w' b':=(P.taut ..).restrict (Ctx.snd .. ≫ Ctx.snd ..)
 let o:G.pt (.id K):=0
 let s:C (.of o):=
  (⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩)
 let r:G.pt f:=(P.fst u,P.fst v,P.fst w,P.snd v)
 let t:C (.of r):=(⟨u,rfl,huv⟩,⟨v,rfl,rfl⟩,⟨w,rfl,hvw.symm⟩)
 refine Join.assocVal (X:=G.space) (p := .of o) (q := .of r) J U V (d.detect (d.prod ha (d.prod ha (d.prod ha hb)))) s t W ?_
 change J.add (J.add e.val e.val) e.val=J.add e.val (J.add e.val e.val)
 rw [h]
lemma Join.laws (f:K →+* S):J.Laws f where
 comm:=J.comm d ha hb e
 assoc:=J.assoc d ha hb e h
variable (D:P.flip.Join) (k:D.add e.val e.val=e.val)
include k
lemma interchange {u v w z:P.E f}
  (p:P.snd u=P.snd v) (q:P.snd w=P.snd z)
  (r:P.fst u=P.fst w) (l:P.fst v=P.fst z):
  D.add (J.add u v) (J.add w z)=J.add (D.add u w) (D.add v z):=by
 let G:=(A.prod A).prod (B.prod B)
 let a:=precomp (Sch.prodFst _ (B.space.prod B.space)) (GS.Var.fst A A.space)
 let a':=precomp (Sch.prodFst _ (B.space.prod B.space)) (GS.Var.snd A.space A)
 let b:=precomp (Sch.prodSnd (A.space.prod A.space) _) (GS.Var.fst B B.space)
 let b':=precomp (Sch.prodSnd (A.space.prod A.space) _) (GS.Var.snd B.space B)
 let C:=((P.ctx a b).prod (P.ctx a' b)).prod ((P.ctx a b').prod (P.ctx a' b'))
 let U:P.Token C a b:=(P.taut ..).restrict (Ctx.fst .. ≫ Ctx.fst ..)
 let V:P.Token C a' b:=(P.taut ..).restrict (Ctx.fst .. ≫ Ctx.snd ..)
 let W:P.Token C a b':=(P.taut ..).restrict (Ctx.snd .. ≫ Ctx.fst ..)
 let Z:P.Token C a' b':=(P.taut ..).restrict (Ctx.snd .. ≫ Ctx.snd ..)
 let o:G.pt (.id K):=0
 let s:C (.of o):=
  ((⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩),⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩)
 let s₂:G.pt f:=((P.fst u,P.fst v),P.snd u,P.snd z)
 let t:C (.of s₂):=
  ((⟨u,rfl,rfl⟩,⟨v,rfl,p.symm⟩),⟨w,r.symm,q⟩,⟨z,l.symm,rfl⟩)
 refine Join.squareVal (X:=G.space) (p := .of o) (q := .of s₂) J U V (d.detect (d.prod (d.prod ha ha) (d.prod hb hb))) s t D W Z ?_
 change D.add (J.add e.val e.val) (J.add e.val e.val) =
  J.add (D.add e.val e.val) (D.add e.val e.val)
 rw [h,k,h]
def grid (f:K →+* S):FrameGrid S (A.pt f) (B.pt f) where
 E:=P.E f
 fst:=P.fst
 snd:=P.snd
 h:=J.side (J.laws d ha hb e h f)
 v:=D.side (D.laws d hb ha e.flip k f)
 interchange:=interchange d ha hb e J h D k
 fst_smul:=P.fst_smul
 snd_smul:=P.snd_smul
 torsor a b:=
  let ⟨_,s⟩:=P.exists_smul a b
  ⟨_,s,fun _ t => P.smul_injective _ (t.trans s.symm)⟩
 smul_h r _ _ h':=(J.smul_left r h').symm
 smul_v r _ _ h':=(D.smul_left r h').symm
def biext:Biext A B where
 obj:=grid d ha hb e J h D k
 map:=P.map
 fst_map:=P.fst_map
 snd_map:=P.snd_map
 map_h:=J.naturality
 map_v:=D.naturality
 line:=P.line
 frame:=P.frame
 point_frame:=P.point_frame
 frame_smul:=P.frame_smul
 frame_map:=P.frame_map
end Abelian
end Panel
namespace RigidDomain
variable (d:RigidDomain R) (hg:d.good G) (hh:d.good H)
include d hg hh
lemma exists_normalized
  (L:LineBundle (G.space.prod H.space)) (h:G.BiPrimitive H L.cl)
  (e:(L.fiber (f := .id R) (0:(G.prod H).pt _)).Frame):
  ∃ P:Biext G H,(⟨P.line,P.frame ((P.obj _).h.zero 0)⟩:
   Σ M:LineBundle (G.space.prod H.space),M.Total (.id R)) =
   ⟨L,⟨_,e⟩⟩:=by
 let Q:=Panel.canonical L
 let a:Q.Origin:=⟨⟨(0:(G.prod H).pt _),e⟩,rfl,rfl⟩
 obtain ⟨J,k⟩:=Panel.join_exists h.left a
 obtain ⟨D,r⟩:=Panel.join_exists h.right a.flip
 let P:=Panel.biext d hg hh a J k D r
 refine ⟨P, ?_⟩
 have eq:(P.obj (.id R)).h.zero 0=a.val:=((P.obj _).h.add_self_eq _ k).symm
 rw [eq]
 rfl
lemma exists_of_line (L:LineBundle (G.space.prod H.space)) (h:G.BiPrimitive H L.cl):
  ∃ P:Biext G H,P.line=L:=by
 have:Nonempty (L.fiber (f := .id R) (0:(G.prod H).pt _)).Frame:=by
  rw [← L.ofPt_cl_zero]
  change pairCls (ofPt (0:G.pt (.id R))) (ofPt (0:H.pt (.id R))) _=0
  rw [map_zero,h.left.zero_pull]
 obtain ⟨P,e⟩:=d.exists_normalized hg hh L h this.some
 exact ⟨P,congrArg Sigma.fst e⟩
lemma exists_biext_iff (p:(G.space.prod H.space).Pics):
  (∃ P:Biext G H,P.line.cl=p) ↔ G.BiPrimitive H p:=by
 refine ⟨by rintro ⟨P,rfl⟩; exact P.biPrimitive,?_⟩
 induction p using Sch.Pics.induction
 intro h
 obtain ⟨P,rfl⟩:=d.exists_of_line hg hh _ h
 exact ⟨P,rfl⟩
end RigidDomain
namespace Biext
variable {K:Type} [Field K] {A B:GS K} [ha:A.IsAV] [hb:B.IsAV]
lemma exists_iff (p:(A.space.prod B.space).Pics):
  (∃ P:Biext A B,P.line.cl=p) ↔ A.BiPrimitive B p:=
 (RigidDomain.av K).exists_biext_iff ha hb p
end Biext
end CurveBSD.BSD.Common
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Transport
open SharedCat Score Filter Topology
variable {u:Ultrafilter ℕ} {X:ℕ → Type*} [∀ n,CompleteLattice (X n)]
 [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
 {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable (tr:Transport u X Y) {f g : ∀ n,Score (X n)}
lemma Rec.const (c):tr.Rec (fun _ => const c):=by
 exact Proof.rec_const tr c
lemma Rec.zero:tr.Rec (fun _ => 0) := .const tr 0
variable {tr}
lemma Rec.shift (hf:tr.Rec f) (c):tr.Rec (fun n => (f n).shift c):=by
 exact Proof.rec_shift hf c
lemma Rec.scale (hf:tr.Rec f) (c):tr.Rec (fun n => (f n).scale c):=by
 exact Proof.rec_scale hf c
lemma Rec.inf (hf:tr.Rec f) (hg:tr.Rec g):tr.Rec (fun n => f n⊓g n):=by
 exact Proof.rec_inf hf hg
lemma Rec.add (hf:tr.Rec f) (hg:tr.Rec g)
  (hs : ∀ᶠ n in u,(f n+g n).Split):tr.Rec (fun n => f n+g n):=by
 exact Proof.rec_add hf hg hs
lemma Rec.of_approx (hf:Uniform u f) (hs : ∀ᶠ n in u,(f n).Split)
  (ha : ∀ ε:ℝ,0<ε → ∃ g,tr.Rec g ∧ ∀ᶠ n in u,
   f n≤(g n).shift ε∧g n≤(f n).shift ε):tr.Rec f:=by
 exact Proof.of_approx hf hs ha
variable (tr)
lemma send_inf (hf:tr.Rec f) (hg:tr.Rec g):
  tr.send (fun n => f n⊓g n)=tr.send f⊓tr.send g:=by
 exact Proof.send_inf tr hf hg
lemma Rec.size_level {tr:Transport u X Y} (hf:tr.Rec f) (a):
  size ((tr.send f).level a)=size ((tr.bar f).level a):=by
 exact Proof.size_level hf a
section
variable {ι:Type*} (s:Finset ι) (hne:s.Nonempty) (x:ι → ∀ n,Score (X n))
  (hx : ∀ i∈s,tr.Rec (x i))
include hx
lemma Rec.inf':tr.Rec (fun n => s.inf' hne (fun i => x i n)):=by
 classical
 induction hne using Finset.Nonempty.cons_induction with
 | singleton i =>
   simp only [Finset.inf'_singleton]
   exact hx _ (Finset.mem_singleton_self i)
 | cons i s hi hs ih =>
   simp only [Finset.inf'_cons hs]
   refine .inf (hx _ (Finset.mem_cons_self ..)) (ih fun j hj => hx _ ?_)
   exact Finset.mem_cons_of_mem hj
end
omit [CompleteSpace Y] in
lemma stable_of_tracks {φ:BoundedLatticeHom (∀ n,X n) Y}
  {F:Score Y} (h:Tracks φ f F)
  (hsize : ∀ x,Tendsto (fun n => size (x n)) ↑u (𝓝 (size (φ x))))
  (m:ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ a,size ((f n).level a)=m a) (a):
  φ (fun n => (f n).level a)=F.level a∧size (F.level a)=m a:=by
 have hmφ (b):size (φ (fun n => (f n).level b))=m b:=
  tendsto_nhds_unique (hsize _) (tendsto_const_nhds.congr' (by
   filter_upwards [hm] with n hn
   exact (hn b).symm))
 have hmcts:Tendsto m (𝓝[<] a) (𝓝 (m a)):=by
  obtain ⟨n,hn⟩:=hm.exists
  rw [← funext hn]
  exact (continuous_size.tendsto _).comp ((f n).tendsto_level_left a)
 have e:φ (fun n => (f n).level a)=F.level a:=by
  apply eq_of_le_of_size_le (h.le_level a)
  rw [hmφ]
  apply ge_of_tendsto hmcts
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← hmφ]
  exact size_mono (h.level_le hb)
 rw [← e]
 exact ⟨rfl,hmφ a⟩
lemma level_bar_stable (hf:Uniform u f)
  (m:ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ a,size ((f n).level a)=m a) (a):
  tr.cut (fun n => (f n).level a)=(tr.bar f).level a ∧
   size ((tr.bar f).level a)=m a:=
 stable_of_tracks (tr.tracks hf) tr.tendsto m hm a
variable {ι:Type*} (R : ∀ n,Score (X n))
  (hR:tr.Rec R) (hR0 : ∀ᶠ n in u,R n≤0)
  (hRs : ∀ᶠ n in u,(R n).Split)
  (hP:tr.cut (fun n => (R n).level 0)=(tr.bar R).level 0)
  (x:ι → ∀ n,Score (X n))
  (hx : ∀ i,tr.Rec (x i))
  (hsplit : ∀ e:Term ι, ∀ᶠ n in u,
   (e.eval (fun i => (x i n).restrict ((R n).level 0))).Split)
include hR hR0 hRs hP hx hsplit
lemma boost (e₁ e₂:Term ι):
  let y i:=(tr.send (x i)).restrict ((tr.send R).level 0)
  let z i:=(tr.bar (x i)).restrict ((tr.bar R).level 0)
  (∀ a,size ((e₁.eval y).level a)=size ((e₁.eval z).level a)) ∧
   (e₁.eval y).pair (e₂.eval y)=(e₁.eval z).pair (e₂.eval z):=by
 exact Proof.boost tr R hR hR0 hRs hP x hx hsplit e₁ e₂
end CurveBSD.BSD.P2.Primary.Transport
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
universe v u w v' u'
namespace BSD.H2.Pred
variable {L:Type u} [Category.{v} L] [Preadditive L]
 {X:L → Type w} [∀ A,PartialOrder (X A)]
 {P:Pred X}
 {C:Type u'} [Category.{v'} C] [Abelian C]
open CurveBSD.CategoryTheory.Subobject (MapsTo)
namespace Chart
variable {F:L ⥤ C} (c:P.Chart F) {A B T:L} {x:X A} {f:A ⟶ B} {y:X B}
lemma mapsTo_iff:MapsTo (F.map f) (c.sub x) (c.sub y) ↔ P.carry x f y:=
 c.carry_iff.symm
lemma carry_iff_le_pull:
  P.carry x f y ↔ c.sub x≤(c.sub y).pull (F.map f):=
 c.carry_iff.trans Subobject.push_le_iff_le_pull
lemma push_iff:P.Push x f y ↔ c.sub y=(c.sub x).push (F.map f):=by
 constructor
 · intro h
   refine eq_of_forall_ge_iff (fun M => ?_)
   obtain ⟨z,rfl⟩:=c.sub.surjective M
   rw [← c.carry_iff,c.sub.le_iff_le,h.le_iff]
 · intro h D g t
   rw [c.carry_iff,c.carry_iff,F.map_comp,Subobject.push_comp,h]
lemma trans_iff {e:A ≅ B}:
  P.Trans x e y ↔ c.sub y=(c.sub x).push (F.map e.hom):=by
 rw [← c.push_iff]
 constructor
 · intro h D g t
   exact h.carry_from
 · intro h
   exact ⟨h.carry,h.mpr (by simp)⟩
lemma split_iff [F.Additive] {s:SumFrame A B T} {z:X T}:
  P.Split s x y z ↔ c.sub z=(s.image F).bin.subobj (c.sub x) (c.sub y):=by
 constructor
 · intro h
   apply le_antisymm
   · rw [BinSum.subobj_eq_pull]
     exact le_inf (c.carry_iff_le_pull.mp h.fst) (c.carry_iff_le_pull.mp h.snd)
   · exact sup_le (c.carry_iff.mp h.inl) (c.carry_iff.mp h.inr)
 · intro h
   constructor <;> rw [← c.mapsTo_iff,h]
   · exact (s.image F).bin.mapsTo_fst ..
   · exact (s.image F).bin.mapsTo_snd ..
   · exact (s.image F).bin.mapsTo_inl ..
   · exact (s.image F).bin.mapsTo_inr ..
lemma sorts_iff {k i}:
  P.Sorts x f y k i ↔
   c.sub k=c.sub x⊓(c.sub y).pull (F.map f) ∧
   c.sub i=(c.sub x).push (F.map f)⊔c.sub y:=by
 constructor
 · intro h
   constructor
   · refine eq_of_forall_le_iff (fun M => ?_)
     obtain ⟨z,rfl⟩:=c.sub.surjective M
     rw [le_inf_iff, ← c.carry_iff_le_pull,c.sub.le_iff_le,c.sub.le_iff_le,h.le_ker]
   · refine eq_of_forall_ge_iff (fun M => ?_)
     obtain ⟨z,rfl⟩:=c.sub.surjective M
     rw [sup_le_iff, ← c.carry_iff,c.sub.le_iff_le,c.sub.le_iff_le,h.im_le,and_comm]
 · rintro ⟨hk,hi⟩
   constructor
   · intro D g t
     rw [c.carry_iff,c.carry_iff,c.carry_iff,hk,le_inf_iff,
      ← Subobject.push_le_iff_le_pull,F.map_comp,Subobject.push_comp]
   · intro D g t
     rw [c.carry_iff,c.carry_iff,c.carry_iff,hi,Subobject.push_sup,sup_le_iff,
      F.map_comp,Subobject.push_comp,and_comm]
include c
lemma exists_split [F.Additive] (s:SumFrame A B T) (x:X A) (y:X B):
  ∃ z,P.Split s x y z:=by
 obtain ⟨z,hz⟩:=c.sub.surjective ((s.image F).bin.subobj (c.sub x) (c.sub y))
 exact ⟨z,c.split_iff.mpr hz⟩
variable [∀ A,BoundedOrder (X A)]
end Chart
variable (F:L ⥤ C) [F.Additive]
def subobject:Pred (fun A => Subobject (F.obj A)) where
 carry S f T:=MapsTo (F.map f) S T
 carry_id:=by intros; rw [F.map_id,MapsTo.id_iff]
 comp h k:=by rw [F.map_comp]; exact h.comp k
 zero:=by intro _ _ S T; rw [F.map_zero]; exact MapsTo.zero ..
 add h k:=by rw [F.map_add]; exact h.add k
 neg h:=by rw [F.map_neg]; exact h.neg
def subobjectChart:(subobject F).Chart F where
 sub := .refl _
 carry_iff := .rfl
end BSD.H2.Pred
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Primary
open CurveBSD
open SharedCat CurveBSD.BSD.P2.Count Filter CategoryTheory CategoryTheory Limits
open scoped Classical
variable {σ:Scale}
abbrev wire (F:Level) (c:Coords σ) (u:ℝ):CountCat σ:=
 room c F (u•Pole.H)
def cap (F:Level) (c:Coords σ):=c.volume*F.degree
def feed {c d:Coords σ} (F:Level) (u v:ℝ) (M:Mat c d):
  wire F c u ⟶ wire F d v:=
 roomMap c d F _ _ M
def wirePin (F:Level) (c:Coords σ) (u:ℝ) (p:Pole):
  Subobject (wire F c u):=
 imageSubobject (roomIncl c F (u•Pole.H-p) _)
section
variable (σ) {A B:ℕ → Type}
structure Allowed (F:Level) (s:ℝ) (M : ∀ n,Matrix (B n) (A n) Qbar):Prop where
 bound:MatBound σ F (s•Pole.H) M
 entire : ∀ᶠ n in σ.f, ∀ i j,IsIntegral ℤ (M n i j)
def Inj [∀ n,Fintype (A n)] (M : ∀ n,Matrix (B n) (A n) Qbar):=
 ∀ᶠ n in σ.f,Function.Injective (M n).mulVec
end
structure World (σ:Scale) (F:Level) where
 C:Type
 [cat:SmallCategory C]
 [ab:Abelian C]
 [length:Length C]
 [complete:Length.Complete C]
 inc:CountCat σ ⥤ C
 [add:inc.Additive]
 [lim:PreservesFiniteLimits inc]
 [colim:PreservesFiniteColimits inc]
 lenPres:inc.LenPres
 box (c:Coords σ) (u:ℝ) (B:FreqBox) (g:F.G):Subobject (inc.obj (wire F c u))
 loc (c:Coords σ) (u:ℝ):LocTests (Subobject (inc.obj (wire F c u)))
namespace World
noncomputable instance projection1939L67p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection1939L67p2:BsdAux.TypeOf (@ab) := @ab
noncomputable instance projection1939L67p3:BsdAux.TypeOf (@length) := @length
noncomputable instance projection1939L67p4:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection1939L67p5:BsdAux.TypeOf (@add) := @add
noncomputable instance projection1939L67p6:BsdAux.TypeOf (@lim) := @lim
noncomputable instance projection1939L67p7:BsdAux.TypeOf (@colim) := @colim
variable {F:Level} (w:World σ F)
abbrev tape (c:Coords σ) (u:ℝ):w.C:=w.inc.obj (wire F c u)
def through {c d:Coords σ} (u v:ℝ) (M:Mat c d):w.tape c u ⟶ w.tape d v:=
 w.inc.map (feed F u v M)
def dye (c:Coords σ) (u:ℝ) (B:FreqBox) (t:Tint):Subobject (w.tape c u):=
 ⨅ g∈t.fiber F,w.box c u B g
def anchor (c:Coords σ) (u:ℝ) (p:Pole):Subobject (w.tape c u):=
 ⨅ (B:FreqBox) (g:F.G) (_:B.pole (.single F g)≤p),w.box c u B g
def pin (c:Coords σ) (u:ℝ) (p:Pole):Subobject (w.tape c u):=
 (wirePin F c u p).fmap w.inc
def cut (c:Coords σ) (u:ℝ) (p:Pole):Subobject (w.tape c u):=
 w.pin c u p.pin⊓w.anchor c u p.anchor
class Good:Prop where
 anti_box (c:Coords σ) {u} (hu:0≤u) {B B':FreqBox} (h:B≤B') (g):
  w.box c u B' g≤w.box c u B g
 size_joint (c:Coords σ) {u} (hu:0≤u)
  {ι:Type} (s:Finset ι) (B:ι → FreqBox) (g:ι → F.G)
  (hs:(s:Set ι).Pairwise (fun i j => g i=g j → Disjoint (B i).band (B j).band)):
  size (⨅ i∈s,w.box c u (B i) (g i)) =
   cap F c*(u - ∑ i∈s,(B i).μ/F.degree)⁺
 le_pull_box {c d:Coords σ} {u v} (hu:0≤u) (hv:u≤v)
  {M:Mat c d} (hM:Allowed σ F (v-u) M) (B g):
  w.box c u B g≤(w.box d v B g).pull (w.through u v M)
 pull_box {c d:Coords σ} {u v} (hu:0≤u) (hv:u≤v)
  {M:Mat c d} (hM:Allowed σ F (v-u) M) (hi:Inj σ M) (B g):
  (w.box d v B g).pull (w.through u v M)=w.box c u B g
end World
end CurveBSD.BSD.P2.Primary
end
end
