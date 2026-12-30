import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_Period
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P025
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P029
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P031
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Filter
def arch_piece (k n:ℕ) (x:ℝ) :=
  (1-x^(k*(n+1)+1))/((n+1)*(k*(n+1)+1:ℝ))
def arch_series (k:ℕ) (x:ℝ) := ∑' n,arch_piece k n x
def arch (k:ℕ) (x:ℝ) :=
  k*(1-x+x*log x) - arch_series k x
private def H (m:ℕ) := ∑ n∈Finset.range m,(n+1:ℝ)⁻¹
private lemma H_succ (m):H (m+1)=H m+(m+1:ℝ)⁻¹:=Finset.sum_range_succ _ _
private lemma telescope (f:ℕ→ℝ) (h:∀ n,f (n+1)≤f n)
    (ht:Tendsto f atTop (nhds 0)) :
    HasSum (fun n↦f n - f (n+1)) (f 0):=by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n↦sub_nonneg.mpr (h n))]
  simp_rw [Finset.sum_range_sub']
  simpa using ht.const_sub (f 0)
private lemma diffs (m:ℕ) :
    HasSum (fun n:ℕ↦(n+1:ℝ)⁻¹ - (n+m+1:ℝ)⁻¹) (H m):=by
  induction m with
  | zero=>simp [H]
  | succ m ih =>
    have ht:Tendsto (fun n:ℕ↦(n+m+1:ℝ)⁻¹) atTop (nhds 0):=by
      simpa [Function.comp_def] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp (tendsto_add_atTop_nat m)
    have h:=telescope _ (fun n↦by gcongr;omega) ht
    simp only [Nat.cast_zero,zero_add] at h
    rw [H_succ]
    refine (ih.add h).congr_fun (fun n ↦ ?_)
    push_cast
    ring_nf
open Moments
private lemma sqsum:Summable (fun n:ℕ↦1/(n+1:ℝ)^2):=by
  simpa [Function.comp_def] using
    (summable_one_div_nat_pow.mpr (by norm_num:1<2)).comp_injective Nat.succ_injective
lemma arch_piece_bound {k:ℕ} (hk:0<k) (n:ℕ) {x:ℝ} (hx:x∈I) :
    ‖arch_piece k n x‖ ≤ 1/(n+1:ℝ)^2:=by
  have hpow:x^(k*(n+1)+1)≤1:=pow_le_one₀ hx.1 hx.2
  rw [arch_piece,Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  exact div_le_div₀ (by norm_num) (by exact sub_le_self _ (pow_nonneg hx.1 _)) (by positivity) (by (rw [sq];apply mul_le_mul_of_nonneg_left _ (by positivity);linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤ k by exact_mod_cast hk) (show (0:ℝ)≤ n+1 by positivity)]))
lemma arch_hasSum {k:ℕ} (hk:0<k) {x:ℝ} (hx:x∈I) :
    HasSum (fun n↦arch_piece k n x) (arch_series k x) :=
  (sqsum.of_norm_bounded (fun n↦arch_piece_bound hk n hx)).hasSum
private lemma series_moment (k n m:ℕ) (hk:0<k) (hs:n+2=k*m) :
    Moment n (arch_series k) (H m):=by
  rw [← (diffs m).tsum_eq]
  refine (Moment.tsum_both (F:=arch_piece k) (fun i ↦ ?_) sqsum ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    field_simp
    rw [show (n:ℝ)=k*m-2 by (rify at *; linarith )]
    ring
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id,id_eq,norm_mul,Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)
private lemma digamma_H (m:ℕ) :
    Complex.digamma (m+1)+(eulerMascheroniConstant:ℂ)=H m:=by
  induction m with
  | zero=>simp [H,Complex.digamma_one]
  | succ m ih =>
    have hn (l:ℕ):(m+1:ℂ) ≠ -l:=by
      intro e;apply_fun Complex.re at e;simp at e;linarith
    rw [H_succ]
    push_cast
    rw [Complex.digamma_apply_add_one _ hn, ← ih];ring
lemma arch_moment (k n m:ℕ) (hk:0<k) (hs:n+2=k*m) :
    Moment n (fun x↦(arch k x:ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ))+(eulerMascheroniConstant:ℂ))):=by
  cases m with
  | zero=>omega
  | succ m =>
    have hm:Moment n (arch k) (-H m):=by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [H_succ]
      field_simp
      (rify at *; linarith )
    refine hm.cast.reval ?_
    rw [Complex.ofReal_neg, ← digamma_H]
    have he:(n+2:ℂ)=k*((m:ℂ)+1):=by exact_mod_cast hs
    rw [he,mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]
lemma arch_one {x:ℝ} (hx:x∈Set.Ico 0 1) :
    arch 1 x=x*log x+(1-x)*log (1-x):=by
  let f (n:ℕ):=(1-x^(n+1))/(n+1:ℝ)
  have ht:Tendsto f atTop (nhds 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun n↦div_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2.le)) (by positivity)
    · exact Eventually.of_forall fun n↦div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hx.1 _)) (by positivity)
  have hx' : |x| < 1:=by (simp only [abs_le,abs_lt] at *; constructor <;> linarith [hx.1,hx.2])
  have h:HasSum (fun n↦f n - f (n+1))
      (arch_series 1 x - (1-x)*(-log (1-x))):=by
    refine ((arch_hasSum (by norm_num) ⟨hx.1,hx.2.le⟩).sub
      ((Real.hasSum_pow_div_log_of_abs_lt_one hx').mul_left (1-x))).congr_fun fun n ↦ ?_
    simp [f,arch_piece]
    field_simp
    ring
  have h':=h.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at h'
  have he:=tendsto_nhds_unique h' (ht.const_sub (f 0))
  rw [show f 0=1-x by simp [f]] at he
  (unfold arch;push_cast;linarith)
lemma arch_small {k:ℕ} (hk:0<k) :
    ∃ A:ℝ,0<A ∧ ∀ x∈I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|):=by
  let B := ∑' n:ℕ,1/(n+1:ℝ)^2
  have hB:0≤B:=tsum_nonneg (fun _↦by positivity)
  refine ⟨k+B,by positivity, ?_⟩
  rintro x ⟨h0,h1⟩
  have hd:=(arch_hasSum hk (by simp [I]:(0:ℝ)∈I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have hp (n:ℕ):arch_piece k n 0 - arch_piece k n x =
      x^(k*(n+1)+1)/((n+1)*(k*(n+1)+1:ℝ)):=by
    rw [arch_piece,arch_piece, ← sub_div]
    simp
  simp_rw [hp] at hd
  have hl:0≤arch_series k 0 - arch_series k x :=
    hasSum_le (fun n↦by positivity) hasSum_zero hd
  have hu:arch_series k 0 - arch_series k x≤x*B:=by
    refine hasSum_le (fun n ↦ ?_) hd (sqsum.hasSum.mul_left x)
    rw [← mul_div_assoc,mul_one,pow_succ]
    exact div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
      (by (rw [sq];apply mul_le_mul_of_nonneg_left _ (by positivity);linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤ k by exact_mod_cast hk) (show (0:ℝ)≤ n+1 by positivity)]))
  (unfold arch;rw [abs_le];have v:= mul_nonneg (mul_nonneg hB h0) (abs_nonneg (log x));have u:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h0;have z:=mul_nonneg hB h0;constructor <;> linarith [mul_le_mul_of_nonneg_left (le_abs_self (log x)) u,mul_le_mul_of_nonneg_left (neg_le_abs (log x)) u])
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {X I:Type*} [MeasurableSpace X] {μ:Measure X}
private lemma bessel_abstract {E:Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V:ℝ} (hV:0<V) (w:I→E)
    (hw:∀ i j, ⟪w i,w j⟫_ℂ=if i=j then (V:ℂ) else 0) (p:E) :
    ∑' i, ‖⟪w i,p⟫_ℂ‖^2≤V * ‖p‖^2:=by
  have ho:Orthonormal ℂ (fun i↦(↑(√V):ℂ)⁻¹•w i):=by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left,inner_smul_right,hw,map_inv₀,Complex.conj_ofReal]
    split
    · exact_mod_cast show (√V)⁻¹*((√V)⁻¹*V)=1 by (have p:=Real.sqrt_pos.mpr hV;field_simp;rw [Real.sq_sqrt hV.le])
    · simp
  have h:=ho.tsum_inner_products_le p
  simp_rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,norm_mul,norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hV.le,
    tsum_mul_left] at h
  exact (inv_mul_le_iff₀ hV).mp h
lemma inner_two {f g:X→ℂ} (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    ⟪hf.toLp _,hg.toLp _⟫_ℂ = ∫ x,g x*conj (f x) ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hx'
  rw [hx,hx',RCLike.inner_apply]
lemma norm_two {f:X→ℂ} (hf:MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ:=by
  rw [← Complex.ofReal_inj,Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj,Complex.sq_norm]
lemma bessel [DecidableEq I] {V:ℝ} (hV:0<V)
    (w:I→X→ℂ) (hw:∀ i,MemLp (w i) 2 μ)
    (ho:∀ i j,(∫ x,w j x*conj (w i x) ∂μ)=if i=j then (V:ℂ) else 0)
    (f:X→ℂ) (hf:MemLp f 2 μ) :
    ∑' i, ‖∫ x,f x*conj (w i x) ∂μ‖^2≤V * ∫ x, ‖f x‖^2 ∂μ:=by
  have h:=bessel_abstract hV (fun i↦(hw i).toLp _)
    (fun i j↦(inner_two ..).trans (ho i j)) (hf.toLp _)
  simpa only [inner_two,norm_two] using h
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory
open scoped ComplexConjugate
variable {ι:Type*} [Fintype ι]
def qf (x:ι→ℝ) := ∑ i,(x i)^2
def gau (a:ℝ) (x:ι→ℝ):=exp (-π*a*qf x)
lemma integral_gau (a:ℝ) :
    (∫ x:ι→ℝ,gau a x)=(√(1/a))^(Fintype.card ι):=by
  simp_rw [gau,qf,neg_mul π,Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f:=fun (_:ι) (x:ℝ) ↦
    exp (-(π*a)*x^2))]
  simp_rw [integral_gaussian,show π/(π*a)=1/a by (have h:=Real.pi_pos;field_simp)]
  rw [Finset.prod_const,Finset.card_univ]
lemma int_gau {a:ℝ} (ha:0<a):Integrable (gau (ι:=ι) a):=by
  by_contra hn
  have:0<(∫ x:ι→ℝ,gau a x):=by rw [integral_gau];positivity
  exact this.ne' (integral_undef hn)
lemma gau_pos (a:ℝ) (x:ι→ℝ):0<gau a x:=Real.exp_pos _
lemma gau_corr (y:ι→ℝ) (x) :
    gau 2 (x+y)*gau 2 x=gau 4 (x+(1/2:ℝ)•y)*gau 1 y:=by
  unfold gau qf
  rw [← exp_add, ← exp_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _↦by ring
lemma integral_corr (y:ι→ℝ) :
    (∫ x,gau 2 (x+y)*gau 2 x)=(1/2:ℝ)^Fintype.card ι*gau 1 y:=by
  simp_rw [gau_corr]
  rw [integral_mul_const,integral_add_right_eq_self,integral_gau,
    show √(1/4)=1/2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
def wave (y x:ι→ℝ) :=
  Complex.exp (2*π*Complex.I*(y ⬝ᵥ x))
lemma wave_shift (y x z:ι→ℝ) :
    wave y (x+z)=wave y x*wave y z:=by
  rw [wave,wave,wave,dotProduct_add,Complex.ofReal_add,mul_add,Complex.exp_add]
lemma wave_norm (y x:ι→ℝ) : ‖wave y x‖ = 1:=by
  simp [wave,Complex.norm_exp,Complex.mul_re]
lemma wave_cont (y:ι→ℝ):Continuous (wave y):=by
  unfold wave dotProduct
  fun_prop
lemma wave_sub (y z x:ι→ℝ) :
    wave y x*conj (wave z x)=wave (y-z) x:=by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_add,sub_eq_add_neg,add_dotProduct,map_ofNat]
lemma wave_integer {y x:ι→ℝ} (h:∃ n:ℤ,y ⬝ᵥ x=n):wave y x=1:=by
  obtain ⟨n,hn⟩:=h
  rw [wave,hn,Complex.ofReal_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]
lemma wave_half {y:ι→ℝ} (hy:y≠0):∃ z,wave y z = -1:=by
  classical
  obtain ⟨i,hi⟩:∃ i,y i≠0:=by by_contra! h;exact hy (funext h)
  refine ⟨Pi.single i (1/2/y i), ?_⟩
  rw [wave,dotProduct_single,mul_div_cancel₀ _ hi, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1;ring
lemma wave_gau (y:ι→ℝ) :
    ‖∫ x,(gau 2 x:ℂ)*conj (wave y x)‖^2 =
      (1/2:ℝ)^Fintype.card ι*gau 1 y:=by
  let b:ℂ:=π*2
  let c (i:ι):ℂ := -(2*π*Complex.I)*y i
  have e (x:ι→ℝ):(gau 2 x:ℂ)*conj (wave y x) =
      Complex.exp (-b * ∑ i,(x i:ℂ)^2 + ∑ i,c i*x i):=by
    simp [gau,wave,qf, ← Complex.exp_conj, ← Complex.exp_add,map_ofNat,
      b,c,dotProduct, ← Finset.mul_sum,mul_assoc]
  have pi:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have hb:0<b.re:=by simpa [b,Complex.mul_re] using Real.pi_pos
  have hc:(∑ i,c i^2)/(4*b) = ↑(-π/2*qf y):=by
    unfold qf b c
    push_cast
    rw [Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow,neg_sq,mul_pow,Complex.I_sq]
    field_simp;ring
  simp_rw [e]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb,hc,
    show ↑π/b=((1/2:ℝ):ℂ) by unfold b;push_cast;field_simp,
    norm_mul,Complex.norm_exp,Complex.ofReal_re,mul_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  rw [pow_two, ← Real.rpow_add (by positivity),
    ← Complex.add_re,add_halves,Complex.natCast_re,Real.rpow_natCast,
    pow_two, ← exp_add,gau]
  congr 2;ring
variable {G:Type*} [AddCommGroup G] [Countable G] {e:G →+ (ι→ℝ)} {v:ℝ}
variable (T:HR.Tiling e v)
def theta (e:G →+ (ι→ℝ)) := ∑' g,gau 1 (e g)
include T in
lemma bounded {a:ℝ} (ha:0<a) :
    ∃ C, ∀ x,Summable (fun g↦gau a (x+e g))∧(∑' g,gau a (x+e g))≤C:=by
  let B:=π*a*(Fintype.card ι*T.rad^2)
  refine T.sample (fun x↦(gau_pos _ _).le) (fun x↦exp B*gau (a/2) x)
    ((int_gau (half_pos ha)).const_mul _) ?_
  intro x y hy
  have h:qf (y+x)≤2*(Fintype.card ι*T.rad^2+qf x):=by
    rw [qf,qf, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    (have u:=(norm_le_pi_norm y i).trans (T.norm_le_rad _ hy);rw [Real.norm_eq_abs] at u;nlinarith [sq_nonneg (y i-x i),sq_le_sq.mpr (u.trans (le_abs_self _))])
  rw [gau,gau, ← exp_add,exp_le_exp]
  (unfold B;linarith [mul_le_mul_of_nonneg_left h (mul_pos Real.pi_pos ha).le])
include T in
lemma summable_theta:Summable (fun g↦gau 1 (e g)):=by
  simpa using ((bounded T zero_lt_one).choose_spec 0).1
def P (e:G →+ (ι→ℝ)) (x:ι→ℝ) := ∑' g,gau 2 (x+e g)
lemma P_meas:Measurable (P e):=by
  unfold P gau qf;fun_prop
omit [Countable G] in
lemma P_period (x) (g):P e (x+e g)=P e x:=by
  unfold P
  simp_rw [add_assoc, ← map_add]
  exact (Equiv.addLeft g).tsum_eq (fun g↦gau 2 (x+e g))
include T
lemma P_bound:∃ C, ∀ x, ‖P e x‖ ≤ C:=by
  obtain ⟨C,h⟩:=bounded T (show 0<2 by norm_num)
  refine ⟨C,fun x ↦ ?_⟩
  rw [P,Real.norm_of_nonneg (tsum_nonneg (fun _↦(gau_pos _ _).le))]
  exact (h x).2
lemma P_energy :
    (∫ x in T.base, ‖(P e x:ℂ)‖^2)=(1/2:ℝ)^Fintype.card ι*theta e:=by
  simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  obtain ⟨C,hC⟩:=P_bound T
  have hi:Integrable (fun x↦P e x*gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul P_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ x,P e x*gau 2 x:=by
        rw [← T.integral_period hi]
        simp_rw [pow_two,P_period,tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x,gau 2 (x+e g)*gau 2 x:=by
        simp_rw [P, ← tsum_mul_right]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul,Real.norm_of_nonneg (gau_pos ..).le,integral_corr]
          exact (summable_theta T).mul_left _
    _=_:=by simp_rw [integral_corr,tsum_mul_left];rfl
lemma wave_P (y:ι→ℝ) (hy:∀ g,wave y (e g)=1) :
    ‖∫ x in T.base,(P e x:ℂ)*conj (wave y x)‖^2 =
      (1/2:ℝ)^Fintype.card ι*gau 1 y:=by
  have hi:Integrable (fun x↦(gau 2 x:ℂ)*conj (wave y x)) :=
    (int_gau (by norm_num)).ofReal.mul_bdd (wave_cont y).star.aestronglyMeasurable
      (c:=1) (Filter.Eventually.of_forall fun x↦by simp [wave_norm])
  rw [← wave_gau, ← T.integral_period hi]
  simp_rw [wave_shift,hy,mul_one,tsum_mul_right,P,Complex.ofReal_tsum]
lemma wave_zero (y:ι→ℝ) (hy:∀ g,wave y (e g)=1) (hne:y≠0) :
    (∫ x in T.base,wave y x)=0:=by
  obtain ⟨z,hz⟩:=wave_half hne
  have hi:IntegrableOn (wave y) T.base :=
    (integrableOn_const (C:=(1:ℝ)) T.vol_lt_top.ne).mono'
      (wave_cont y).aestronglyMeasurable (Filter.Eventually.of_forall fun x↦(wave_norm y x).le)
  have h:=HR.Tiling.integral_shift_invariant e T hi
    (fun x g↦by rw [wave_shift,hy,mul_one]) z
  simp_rw [wave_shift,hz,mul_neg_one,integral_neg] at h
  exact neg_eq_self.mp h
lemma poisson_ge {I:Type*} (y:I→ι→ℝ) (hy:Function.Injective y)
    (pairing:∀ i g, ∃ n:ℤ,y i ⬝ᵥ e g=n) :
    ∑' i,gau 1 (y i)≤exp v*theta e:=by
  classical
  have hp (i g):wave (y i) (e g)=1:=wave_integer (pairing i g)
  have ho (i j):(∫ x in T.base,wave (y j) x*conj (wave (y i) x)) =
      if i=j then (exp v:ℂ) else 0:=by
    simp_rw [wave_sub]
    split
    · subst j
      simp [wave,T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g↦by rw [← wave_sub,hp,hp];simp)
        (sub_ne_zero.mpr (fun he↦h (hy he.symm)))
  have:IsFiniteMeasure (volume.restrict T.base):=⟨by simpa using T.vol_lt_top⟩
  obtain ⟨C,hC⟩:=P_bound T
  have h:=bessel (exp_pos v) (fun i↦wave (y i))
    (fun i ↦ .of_bound (wave_cont _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _↦(wave_norm ..).le)) ho
    (fun x↦(P e x:ℂ)) (.of_bound P_meas.complex_ofReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x↦by rw [Complex.norm_real];exact hC x))
  simp_rw [fun i↦wave_P T _ (hp i),tsum_mul_left,P_energy T] at h
  (apply le_of_mul_le_mul_left _ (show 0<(1/2:ℝ)^Fintype.card ι by positivity);linarith)
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real NumberField Module
open scoped nonZeroDivisors
variable (K:Type*) [Field K] [NumberField K]
def offset:ℝ:=finrank ℚ K*rdLog K/2
abbrev Y:=InfinitePlace K→ℝ
variable {K}
def sumArch (y:Y K):ℝ := ∑ w,(w.mult:ℝ)*y w
def deg (J:FI K) (y:Y K):=offset K+mass J+sumArch y
lemma sumArch_eq (y:Y K) :
    sumArch y = ∑ σ:Arch K,y (.mk σ):=by
  classical
  unfold sumArch
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun σ↦y (.mk σ))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g:=fun _↦y w)
    (fun _ h↦congrArg y (Finset.mem_filter.mp h).2),Finset.sum_const,
    InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]
lemma det_basis (J:FI K) [DecidableEq (Arch K)] :
    |(Matrix.of (fun σ i↦hart σ ((latBasis J) i).val)).det| =
      exp (offset K+mass J):=by
  let b:=(RingOfIntegers.basis K).reindex (HR.archIdx (integralBasis K))
  let b':=b.localizationLocalization ℚ ℤ⁰ K
  let a (i):=((latBasis J) i).val
  have hd:Algebra.discr ℚ a =
      (FractionalIdeal.absNorm J.val)^2*Algebra.discr ℚ b':=by
    have h:=Algebra.discr_of_matrix_vecMul b' (b'.toMatrix a)
    rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply] at h
    have hn : |b'.det a| = _ :=
      FractionalIdeal.abs_det_basis_change b J.val (latBasis J)
    rwa [← hn,sq_abs]
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  rw [HR.hart_det a,hd]
  unfold b'
  rw [Algebra.discr_localizationLocalization,discr_eq_discr,Rat.cast_mul,Rat.cast_pow,
    abs_mul,abs_of_nonneg (sq_nonneg _),exp_add,mul_pow,mass,exp_log (absNorm_pos J),
    offset,pow_two (exp _), ← exp_add,add_halves,exp_rdLog,mul_comm]
  simp
def lat (J:FI K) (y:Y K):Node J →+ (Arch K→ℝ) where
  toFun x σ:=exp (y (.mk σ))*hart σ x.val
  map_zero':=by ext;simp
  map_add':=by intros;ext;simp [mul_add]
omit [NumberField K] in
lemma lat_apply (J:FI K) (y:Y K) (x) (σ) :
    lat J y x σ=exp (y (.mk σ))*hart σ x.val:=rfl
lemma lat_tile (J:FI K) (y:Y K):Nonempty (HR.Tiling (lat J y) (deg J y)):=by
  classical
  let e (σ:Arch K):=(Pi.evalAddMonoidHom (fun _:Arch K↦ℝ) σ).comp (lat J y)
  have h : |(Matrix.of fun σ i↦e σ (latBasis J i)).det| = exp (deg J y):=by
    change |(Matrix.of fun σ i↦exp (y (.mk σ))*hart σ (latBasis J i).val).det| = _
    have d:=Matrix.det_mul_column (fun σ↦exp (y (.mk σ)))
        (Matrix.of fun σ i↦hart σ (latBasis J i).val)
    simp only [Matrix.of_apply] at d
    rw [d, ← exp_sum,abs_mul,abs_of_pos (exp_pos _),det_basis,
      ← sumArch_eq,mul_comm, ← exp_add]
    rfl
  exact ⟨(HR.tiling_basis e (latBasis J) (deg J y) h).choose⟩
lemma deg_dual (J:FI K) (y:Y K) :
    deg (dual J) (-y) = -deg J y:=by
  simp only [deg,mass_dual,offset,sumArch,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring
omit [NumberField K] in
lemma arch_mk_star (σ:Arch K):InfinitePlace.mk (star σ)=InfinitePlace.mk σ :=
  InfinitePlace.mk_conjugate_eq σ
lemma qf_lat (J:FI K) (y:Y K) (x) :
    qf (lat J y x)=sumArch (fun w↦(exp (y w)*w x.val)^2):=by
  rw [sumArch_eq]
  simp_rw [qf,lat_apply,mul_pow]
  exact sum_weight_hart_sq x.val (fun σ↦exp (y (.mk σ))^2)
    (fun σ↦by rw [arch_mk_star])
lemma lat_inj (J:FI K) (y:Y K):Function.Injective (lat J y):=by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hn
  have hv:x.val≠0:=fun h↦hn (Subtype.ext h)
  have:0<qf (lat J y x):=by
    rw [qf_lat,sumArch_eq]
    exact Finset.sum_pos (fun σ _↦pow_pos
      (mul_pos (exp_pos _) ((InfinitePlace.mk σ).val.pos hv)) _) Finset.univ_nonempty
  simp [hx,qf] at this
lemma pairing (J:FI K) (y:Y K) (i:Node (dual J)) (g:Node J) :
    ∃ n:ℤ,(fun σ↦lat (dual J) (-y) i (star σ)) ⬝ᵥ lat J y g=n:=by
  obtain ⟨n,hn⟩ :=
    (FractionalIdeal.mem_dual (A:=ℤ) (K:=ℚ) J.ne_zero).mp i.property _ g.property
  rw [Algebra.traceForm_apply,mul_comm] at hn
  refine ⟨n, ?_⟩
  refine Eq.trans ?_ ((hart_pairing g.val i.val).trans (by rw [← hn];simp))
  unfold dotProduct
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  beta_reduce
  rw [lat_apply,lat_apply,Pi.neg_apply,arch_mk_star,exp_neg]
  field_simp
lemma gau_star (f:Arch K→ℝ) :
    gau 1 (fun σ↦f (star σ))=gau 1 f:=by
  have q:qf (fun σ↦f (star σ))=qf f :=
    Equiv.sum_comp (star_involutive.toPerm (star:Arch K→_)) (fun σ↦(f σ)^2)
  rw [gau,q];rfl
lemma theta_dual_le (J:FI K) (y:Y K) :
    theta (lat (dual J) (-y))≤exp (deg J y)*theta (lat J y):=by
  have:=countable_field K
  obtain ⟨T⟩:=lat_tile J y
  have hinj:Function.Injective (fun i σ↦lat (dual J) (-y) i (star σ)):=by
    intro a b h
    apply lat_inj (dual J) (-y)
    funext σ
    simpa using congrFun h (star σ)
  simpa only [gau_star,theta] using poisson_ge T _ hinj (pairing J y)
lemma theta_eq (J:FI K) (y:Y K) :
    theta (lat J y)=exp (-deg J y)*theta (lat (dual J) (-y)):=by
  have h:=theta_dual_le (dual J) (-y)
  rw [dual_dual,neg_neg,deg_dual] at h
  refine le_antisymm h ?_
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact theta_dual_le J y
lemma theta_conv (J:FI K) (y:Y K) :
    Summable (fun x↦gau 1 (lat J y x)):=by
  have:=countable_field K
  exact summable_theta (lat_tile J y).some
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real MeasureTheory NumberField
open scoped ENNReal
variable (K:Type*) [Field K] [NumberField K]
structure Point where
  J:FI K
  y:Y K
variable {K}
namespace Point
instance:MeasurableSpace (Point K) :=
  ⨅ J,MeasurableSpace.map (mk J) inferInstance
omit [NumberField K] in
lemma meas_mk (J:FI K):Measurable (mk J):=by
  rw [measurable_iff_le_map]
  exact iInf_le (fun J↦MeasurableSpace.map (mk J) inferInstance) J
omit [NumberField K] in
lemma meas_of_mk {A:Type*} [MeasurableSpace A] {f:Point K→A}
    (h:∀ J,Measurable (fun y↦f ⟨J,y⟩)):Measurable f:=by
  rw [measurable_iff_comap_le]
  refine le_iInf fun J s hs ↦ ?_
  obtain ⟨t,ht,rfl⟩:=hs
  exact h J ht
def vol:Measure (Point K) :=
  Measure.sum fun J↦volume.map (mk J)
lemma integrate {f:Point K→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻ x,f x ∂vol) = ∑' J, ∫⁻ y,f ⟨J,y⟩:=by
  rw [vol,lintegral_sum_measure]
  simp_rw [lintegral_map hf (meas_mk _)]
def D (p:Point K):Point K:=⟨dual p.J, -p.y⟩
def shift (z:Y K) (p:Point K):Point K:=⟨p.J,p.y+z⟩
def move (x:Kˣ) (p:Point K):Point K:=⟨p.J/prin x,p.y+archLog x⟩
lemma meas_D:Measurable (@D K _ _) :=
  meas_of_mk fun J↦(meas_mk (dual J)).comp (by fun_prop)
omit [NumberField K] in
lemma meas_shift (z:Y K):Measurable (shift z) :=
  meas_of_mk fun J↦(meas_mk J).comp (measurable_id'.add_const z)
lemma meas_move (x:Kˣ):Measurable (move x) :=
  meas_of_mk fun J↦(meas_mk (J/prin x)).comp (measurable_id'.add_const (archLog x))
variable {f:Point K→ℝ≥0∞}
lemma integrate_D (hf:Measurable f) :
    (∫⁻ p,f (D p) ∂vol) = ∫⁻ p,f p ∂vol:=by
  rw [integrate (hf.fun_comp meas_D),integrate hf]
  unfold D
  refine Eq.trans (tsum_congr (fun J↦lintegral_neg_eq_self (fun y↦f ⟨dual J,y⟩))) ?_
  exact (Function.Involutive.toPerm dual dual_dual).tsum_eq (fun J ↦ ∫⁻ y,f ⟨J,y⟩)
lemma integrate_shift (hf:Measurable f) (z:Y K) :
    (∫⁻ p,f (shift z p) ∂vol) = ∫⁻ p,f p ∂vol:=by
  rw [integrate (hf.fun_comp (meas_shift z)),integrate hf]
  exact tsum_congr fun J↦lintegral_add_right_eq_self (fun y↦f ⟨J,y⟩) z
lemma integrate_move (hf:Measurable f) (x:Kˣ) :
    (∫⁻ p,f (move x p) ∂vol) = ∫⁻ p,f p ∂vol:=by
  rw [integrate (hf.fun_comp (meas_move x)),integrate hf]
  refine Eq.trans (tsum_congr (fun J ↦
    lintegral_add_right_eq_self (fun y↦f ⟨J/prin x,y⟩) (archLog x))) ?_
  exact (Equiv.divRight (prin x)).tsum_eq (fun J ↦ ∫⁻ y,f ⟨J,y⟩)
lemma D_D (p:Point K):D (D p)=p:=by simp [D,dual_dual]
omit [NumberField K] in
lemma log_add (x y:Kˣ):archLog (x*y)=archLog x+archLog y:=by
  funext w
  rw [archLog,Units.val_mul,map_mul,log_mul (norm_place_pos w x).ne' (norm_place_pos w y).ne']
  rfl
lemma move_one (p:Point K):move 1 p=p:=by
  have e:archLog (1:Kˣ)=0:=by ext;simp [archLog]
  simp [move,e]
lemma move_move (x y:Kˣ) (p:Point K) :
    move y (move x p)=move (x*y) p:=by
  simp [move,log_add,add_assoc,div_div]
lemma D_move (x:Kˣ) (p:Point K) :
    D (move x p)=move x⁻¹ (D p):=by
  have e:archLog x⁻¹ = -archLog x:=by ext;simp [archLog]
  simp [D,move,e,div_eq_mul_inv,dual_mul,add_comm]
lemma shift_move (x:Kˣ) (z:Y K) (p:Point K) :
    shift z (move x p)=move x (shift z p):=by simp [shift,move,add_right_comm]
def b (p:Point K):=deg p.J p.y
lemma meas_b:Measurable (@b K _ _):=by
  refine meas_of_mk fun J ↦ ?_
  change Measurable (deg J)
  unfold deg sumArch;fun_prop
lemma b_D (p:Point K):b (D p) = -b p:=deg_dual ..
lemma sumArch_add (y z:Y K):sumArch (y+z)=sumArch y+sumArch z:=by
  simp [sumArch,mul_add,Finset.sum_add_distrib]
lemma b_shift (z:Y K) (p:Point K):b (shift z p)=b p+sumArch z:=by
  simp [b,deg,shift,sumArch_add,add_assoc]
lemma b_move (x:Kˣ) (p:Point K):b (move x p)=b p:=by
  have h:mass (prin x)=sumArch (archLog x):=mass_prin x
  simp [b,deg,move,div_eq_mul_inv,mass_mul,mass_inv,h,sumArch_add]
  ring
def weight (y:Y K) :=
  exp (-π*sumArch (fun w↦(exp (y w))^2))
open Classical in
def W (p:Point K):ℝ≥0∞ :=
  if 1≤p.J then ENNReal.ofReal (weight p.y) else 0
lemma meas_W:Measurable (@W K _ _):=by
  refine meas_of_mk fun J ↦ ?_
  by_cases h:1≤J
  · simp only [W,ite_eq_left h]
    unfold weight sumArch
    fun_prop
  · simp [W,h]
def sweep (g:Point K→ℝ≥0∞) (p:Point K) :=
  ∑' x:Kˣ,g (move x p)
lemma countable_units:Countable Kˣ:=by
  have:=countable_field K
  exact Units.val_injective.countable
lemma meas_sweep (hf:Measurable f):Measurable (sweep f):=by
  have:Countable Kˣ:=countable_units
  exact Measurable.tsum fun x↦hf.comp (meas_move x)
lemma sweep_move (x:Kˣ) (p:Point K) :
    sweep f (move x p)=sweep f p:=by
  simp_rw [sweep,move_move]
  exact (Equiv.mulLeft x).tsum_eq (fun y↦f (move y p))
lemma W_support (p:Point K) (x:Kˣ) :
    0<W (move x p)↔(x:K)∈p.J.val:=by
  classical
  rw [W, ← prin_le, ← one_le_div p.J (prin x)]
  change ((0:ℝ≥0∞) < if 1≤(move x p).J then _ else 0)↔1≤(move x p).J
  split <;> simp_all [weight,exp_pos]
lemma W_gau (p:Point K) (x:Kˣ) (hx:(x:K)∈p.J.val) :
    W (move x p)=ENNReal.ofReal (gau 1 (lat p.J p.y ⟨x,hx⟩)):=by
  have h:1≤(move x p).J:=(one_le_div _ _).mpr ((prin_le _ _).mpr hx)
  rw [W,ite_eq_left h,weight,gau,qf_lat,mul_one]
  simp [move,exp_add,archLog,exp_log (norm_place_pos _ x)]
lemma theta_sweep (p:Point K) :
    ENNReal.ofReal (theta (lat p.J p.y))=1+sweep W p:=by
  classical
  rw [theta,ENNReal.ofReal_tsum_of_nonneg (fun _↦(gau_pos ..).le) (theta_conv ..),
    ENNReal.tsum_eq_add_tsum_ite (b:=(0:Node p.J))]
  rw [map_zero,show gau 1 (0:Arch K→ℝ)=1 by simp [gau,qf],ENNReal.ofReal_one]
  congr 1
  let i (x:Function.support (fun x↦W (move x p))):Node p.J :=
    ⟨x.val,(W_support p x.val).mp (pos_iff_ne_zero.mpr x.property)⟩
  unfold sweep
  refine tsum_eq_tsum_of_ne_zero_bij i
    (fun _ _ h↦Subtype.ext (Units.ext (congrArg Subtype.val h))) ?_ ?_
  · intro g hg
    have hn:g.val≠0:=by
      intro e
      obtain rfl:g=0:=Subtype.ext e
      simp at hg
    exact ⟨⟨Units.mk0 g.val hn,((W_support ..).mpr g.property).ne'⟩,rfl⟩
  · intro x
    have hx:i x≠0:=fun h↦x.val.ne_zero (congrArg Subtype.val h)
    simpa only [ite_eq_right hx] using (W_gau p x.val (i x).property).symm
lemma poisson (p:Point K) :
    1+sweep W p=ENNReal.ofReal (exp (-p.b))*(1+sweep W p.D):=by
  rw [← theta_sweep, ← theta_sweep,theta_eq,ENNReal.ofReal_mul (exp_pos _).le]
  rfl
lemma sweep_pos (p:Point K):0<sweep W p:=by
  obtain ⟨σ⟩:=(inferInstance:Nonempty (Arch K))
  let x:=latBasis p.J σ
  have hx:x.val≠0:=fun h↦(latBasis p.J).ne_zero σ (Subtype.ext h)
  exact ((W_support p (Units.mk0 x.val hx)).mpr x.property).trans_le (show _ ≤ sweep W p from ENNReal.le_tsum (f:=fun u=>W (move u p)) (Units.mk0 x.val hx))
lemma sweep_lt_top (p:Point K):sweep W p < ⊤ :=
  (le_add_self.trans_eq (theta_sweep p).symm).trans_lt ENNReal.ofReal_lt_top
def partition (p:Point K):=W p/sweep W p
lemma meas_partition:Measurable (@partition K _ _):=meas_W.div (meas_sweep meas_W)
lemma partition_mul (p:Point K):partition p*sweep W p=W p :=
  ENNReal.div_mul_cancel (sweep_pos p).ne' (sweep_lt_top p).ne
lemma unity (p:Point K):sweep partition p=1:=by
  rw [sweep]
  simp_rw [partition,sweep_move,div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact ENNReal.div_self (sweep_pos p).ne' (sweep_lt_top p).ne
lemma exchange {g:Point K→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    (∫⁻ p,f p*sweep g p ∂vol) = ∫⁻ p,sweep f p*g p ∂vol:=by
  have:Countable Kˣ:=countable_units
  simp_rw [sweep, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun x↦(hf.fun_mul (hg.fun_comp (meas_move x))).aemeasurable),
    lintegral_tsum (fun x↦((hf.fun_comp (meas_move x)).fun_mul hg).aemeasurable)]
  refine Eq.trans ?_ ((Equiv.inv Kˣ).tsum_eq _)
  refine tsum_congr fun x ↦ ?_
  rw [← integrate_move (hf.fun_mul (hg.fun_comp (meas_move x))) x⁻¹]
  simp [move_move,move_one]
lemma swap {g:Point K→ℝ≥0∞} (hf:Measurable f)
    (hp:∀ x p,f (move x p)=f p)
    (hg:Measurable g) (h:∀ p,sweep g p=1) :
    (∫⁻ p,f p*g p ∂vol) = ∫⁻ p,f p*partition p ∂vol:=by
  have sw (p:Point K):sweep (fun p↦f p*g p) p=f p:=by
    simp_rw [sweep,hp,ENNReal.tsum_mul_left]
    exact (congrArg (f p * ·) (h p)).trans (mul_one _)
  simpa only [unity,mul_one,sw] using exchange (hf.fun_mul hg) meas_partition
lemma invariant_shift (z:Y K) (hf:Measurable f)
    (hp:∀ x p,f (move x p)=f p) :
    (∫⁻ p,f (shift z p)*partition p ∂vol) = ∫⁻ p,f p*partition p ∂vol:=by
  rw [← integrate_shift ((hf.fun_comp (meas_shift z)).fun_mul meas_partition) (-z)]
  have h (p):shift z (shift (-z) p)=p:=by simp [shift]
  simp_rw [h]
  refine swap hf hp (meas_partition.fun_comp (meas_shift (-z))) (fun p ↦ ?_)
  simp_rw [sweep,shift_move]
  exact unity _
lemma invariant_D (hf:Measurable f)
    (hp:∀ x p,f (move x p)=f p) :
    (∫⁻ p,f (D p)*partition p ∂vol) = ∫⁻ p,f p*partition p ∂vol:=by
  rw [← integrate_D ((hf.fun_comp meas_D).fun_mul meas_partition)]
  simp_rw [D_D]
  refine swap hf hp (meas_partition.fun_comp meas_D) (fun p ↦ ?_)
  simp_rw [sweep,D_move]
  exact ((Equiv.inv Kˣ).tsum_eq (fun x↦partition (move x (D p)))).trans (unity (D p))
end Point
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real MeasureTheory Point Set
open scoped ENNReal
def ep (x:ℝ):=ENNReal.ofReal (exp x)
lemma ep_add (x y:ℝ):ep (x+y)=ep x*ep y:=by
  rw [ep,exp_add,ENNReal.ofReal_mul (exp_pos _).le];rfl
lemma ep_lt_top (x:ℝ):ep x < ⊤ := ENNReal.ofReal_lt_top
lemma ep_mono:Monotone ep :=
  fun _ _ h↦ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)
lemma continuous_ep:Continuous ep:=ENNReal.continuous_ofReal.comp continuous_exp
variable (K:Type*) [Field K] [NumberField K]
def charge:Measure ℝ:=Measure.map Point.b ((Point.vol (K:=K)).withDensity Point.W)
def haar:Measure ℝ:=Measure.map Point.b ((Point.vol (K:=K)).withDensity partition)
lemma charge_ac:charge K ≪ haar K:=by
  have e:Point.W (K:=K)=partition*sweep Point.W :=
    funext fun p↦(partition_mul p).symm
  rw [charge,e,withDensity_mul _ meas_partition (meas_sweep meas_W)]
  exact (withDensity_absolutelyContinuous ..).map meas_b
variable {f:ℝ→ℝ≥0∞}
lemma lintegral_charge (hf:Measurable f) :
    (∫⁻ t,f t ∂(charge K)) = ∫⁻ p:Point K,f (b p)*Point.W p ∂vol:=by
  rw [charge,lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_W (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply,mul_comm (Point.W _)]
lemma lintegral_haar (hf:Measurable f) :
    (∫⁻ t,f t ∂(haar K)) = ∫⁻ p:Point K,f (b p)*partition p ∂vol:=by
  rw [haar,lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_partition (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply,mul_comm (partition _)]
lemma lintegral_combined (hf:Measurable f) :
    (∫⁻ t,f t ∂(haar K+charge K)) =
      ∫⁻ p:Point K,(f (b p)*(1+sweep Point.W p))*partition p ∂vol:=by
  rw [lintegral_add_measure,lintegral_charge K hf,lintegral_haar K hf,
    ← lintegral_add_left ((hf.fun_comp meas_b).fun_mul meas_partition)]
  congr 1;funext p
  rw [← partition_mul p]
  ring
lemma reflect (hf:Measurable f) :
    (∫⁻ t,f t ∂(haar K+charge K)) =
      ∫⁻ t,f (-t)*ep t ∂(haar K+charge K):=by
  rw [lintegral_combined K hf,lintegral_combined K
    ((hf.fun_comp measurable_neg).fun_mul continuous_ep.measurable)]
  rw [← invariant_D ((hf.fun_comp meas_b).fun_mul
    (measurable_const.fun_add (meas_sweep meas_W)))
    (fun x p↦by rw [b_move,sweep_move])]
  congr 1;funext p
  rw [poisson (D p),D_D,b_D,neg_neg, ← mul_assoc (f _)]
  rfl
lemma lintegral_haar_shift (hf:Measurable f) (a:ℝ) :
    (∫⁻ t,f (a+t) ∂(haar K)) = ∫⁻ t,f t ∂(haar K):=by
  let z:Y K:=fun _↦a/Module.finrank ℚ K
  have he:sumArch z=a:=by
    rw [sumArch_eq]
    unfold z
    rw [Finset.sum_const,Finset.card_univ,NumberField.Embeddings.card,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (deg_cast_pos K).ne'
  rw [lintegral_haar K (hf.fun_comp (measurable_const_add _)),lintegral_haar K hf,
    ← invariant_shift z (hf.fun_comp meas_b) (fun x p↦by rw [b_move])]
  simp_rw [b_shift,he,add_comm a]
instance haar_invariant:(haar K).IsAddLeftInvariant :=
  ⟨fun a↦Measure.ext_of_lintegral _ (fun _ hf ↦
    (lintegral_map hf (measurable_const_add _)).trans (lintegral_haar_shift K hf a))⟩
def moment (s:ℝ) := ∫⁻ t,ep (s*t) ∂(charge K)
lemma sweep_ge_one (p:Point K) (h:b p ≤ -1) :
    1 ≤ sweep Point.W p:=by
  have he:2≤ENNReal.ofReal (exp (-b p)):=by
    have:2≤exp (-b p):=by bound [add_one_le_exp (-b p)]
    simpa using ENNReal.ofReal_le_ofReal this
  have:1+1≤1+sweep Point.W p:=by
    rw [poisson p]
    simpa [one_add_one_eq_two] using mul_le_mul' he
      (show 1≤1+sweep Point.W (D p) by exact le_self_add)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this
lemma haar_patch :
    haar K (Ioo (-2) (-1))≤ep 4*moment K 2:=by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_haar K ((show Measurable (1:ℝ→ℝ≥0∞) from measurable_const).indicator
      measurableSet_Ioo),
    moment,lintegral_charge K (show Measurable (fun t↦ep (2*t)) by unfold ep;fun_prop),
    ← lintegral_const_mul' _ _ (ep_lt_top 4).ne]
  apply lintegral_mono
  intro p
  beta_reduce
  by_cases hp:b p∈Ioo (-2) (-1)
  · rw [indicator_of_mem hp,Pi.one_apply,one_mul, ← partition_mul p, ← mul_assoc, ← ep_add]
    have h:1≤ep (4+2*b p):=by
      simpa [ep] using ep_mono (show 0≤4+2*b p by linarith [hp.1])
    trans partition p*sweep Point.W p
    · exact le_mul_of_one_le_right' (sweep_ge_one K p hp.2.le)
    · exact le_mul_of_one_le_left' h
  · simp [hp]
def pole:=(haar K (Icc 0 1)).toReal
lemma haar_eq (h:moment K 2 < ⊤) :
    haar K=ENNReal.ofReal (pole K)•volume:=by
  have:IsLocallyFiniteMeasure (haar K):=by
    refine ⟨fun x ↦ ?_⟩
    let a := -1.5-x
    refine ⟨(a+·) ⁻¹' Ioo (-2) (-1),
      (isOpen_Ioo.preimage (by fun_prop:Continuous (a + ·))).mem_nhds ⟨by (dsimp [a];norm_num <;>linarith),by (dsimp [a];norm_num <;>linarith)⟩, ?_⟩
    rw [measure_preimage_add]
    exact (haar_patch K).trans_lt (ENNReal.mul_lt_top (ep_lt_top _) h)
  let c:ℝ≥0∞ := (haar K).addHaarScalarFactor volume
  have e:haar K=c•volume:=Measure.isAddLeftInvariant_eq_smul _ _
  rw [pole,e,Measure.smul_apply,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,
    smul_eq_mul,mul_one,ENNReal.ofReal_toReal (by simp [c])]
lemma pole_pos (h:moment K 2 < ⊤) (h':0 < moment K 2):0<pole K:=by
  by_contra! hn
  have e:haar K=0:=by rw [haar_eq K h,ENNReal.ofReal_of_nonpos hn,zero_smul]
  have:charge K=0:=by ext s;exact charge_ac K (by rw [e];simp)
  simp [moment,this] at h'
lemma charge_atomless (h:moment K 2 < ⊤) (x:ℝ) :
    charge K {x}=0:=charge_ac K (by rw [haar_eq K h];simp)
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory NumberField Module
open scoped ENNReal
variable (K:Type*) [Field K] [NumberField K]
open Classical in
def k:ℕ:=if ∃ w:InfinitePlace K,w.IsReal then 2 else 1
def d:ℝ:=finrank ℚ K
def copies:=Fintype.card (InfinitePlace K)
def C:ℝ:=d K/2*(rdLog K - log (2*π/k K))
lemma d_pos:0<d K:=deg_cast_pos K
lemma k_cases:k K=1∨k K=2:=by unfold k;split <;> simp
lemma k_pos:0<(k K:ℝ):=by (rcases k_cases K with e|e <;>rw [e] <;> norm_num)
lemma k_rat:k ℚ=2:=ite_eq_left ⟨.mk (Rat.castHom _),
  InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim ..))⟩
lemma k_complex [IsTotallyComplex K]:k K=1:=by
  refine ite_eq_right ?_
  rintro ⟨w,h⟩
  have:w.mult=2:=IsTotallyComplex.mult_eq w
  exact (by decide:¬ (1:ℕ)=2) ((InfinitePlace.mult_isReal ⟨w,h⟩).symm.trans this)
variable [IsGalois ℚ K]
lemma mult_k (w:InfinitePlace K):w.mult*k K=2:=by
  classical
  unfold k
  split
  · next h =>
      obtain ⟨v,hv⟩:=h
      have hw:w.IsReal:=by
        obtain ⟨σ,h⟩:=ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k:=ℚ)
          v.embedding w.embedding (Subsingleton.elim ..)
        rw [← InfinitePlace.mk_embedding v,InfinitePlace.isReal_mk_iff] at hv
        rw [← InfinitePlace.mk_embedding w, ← h,InfinitePlace.isReal_mk_iff]
        exact hv.comp _
      simp [InfinitePlace.mult,hw]
  · next h =>
      have hw:¬ w.IsReal:=fun hw↦h ⟨w,hw⟩
      simp [InfinitePlace.mult,hw]
lemma copies_eq:(copies K:ℝ)=d K*k K/2:=by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq,Finset.sum_mul]
  simp [mult_k]
lemma mult_val (w:InfinitePlace K):(w.mult:ℝ)=2/k K:=by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w
lemma log_integral {a r:ℝ} (ha:0<a) (hr:0<r) :
    (∫ x:ℝ,exp (2*a*x - r*(exp x)^2))=exp (-a*log r)*Gamma a/2:=by
  rw [eq_div_iff (by norm_num), ← integral_mul_const]
  rw [show exp (-a*log r)=(1/r)^a by
    rw [Real.rpow_def_of_pos (by positivity),one_div,log_inv];congr 1;ring]
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have him:(fun x:ℝ↦exp (2*x)) '' univ=Ioi 0:=by
    ext y
    refine ⟨?_,fun hy↦⟨log y/2,trivial,by
      beta_reduce;rw [mul_div_cancel₀ _ (by simp),exp_log hy]⟩⟩
    rintro ⟨x,-,rfl⟩;exact exp_pos _
  rw [← him,integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (f:=fun x↦exp (2*x))
    (f':=fun x↦exp (2*x)*(2*1))
    (fun x _↦((hasDerivAt_id' x).const_mul 2).exp.hasDerivWithinAt)
    (fun x _ y _ h↦exp_le_exp.mpr (by linarith)),setIntegral_univ]
  congr 1;funext x
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,smul_eq_mul,mul_one,
    mul_right_comm (exp (2*x)), ← exp_add, ← exp_add,two_mul x,exp_add x]
  congr 2;ring
def infFactor (s:ℝ) :=
  exp (C K*s)*(Gamma (s/k K)/2)^copies K
omit [IsGalois ℚ K] in
lemma infFactor_pos {s:ℝ} (hs:0<s):0 < infFactor K s:=by
  have:=Gamma_pos_of_pos (div_pos hs (k_pos K))
  unfold infFactor;positivity
lemma cell_mellin (J:FI K) {s:ℝ} (hs:0<s) :
    (∫ y:Y K,exp (s*deg J y)*Point.weight y) =
      infFactor K s*exp (s*mass J):=by
  let r:=2*π/k K
  have hr:0<r:=by have:=k_pos K;unfold r;positivity
  let a:=s/k K
  have ha:0<a:=div_pos hs (k_pos K)
  let c:=s*(offset K+mass J)
  have cell (y):exp (s*deg J y)*Point.weight y=exp c *
      ∏ w,exp (2*a*y w - r*(exp (y w))^2):=by
    rw [Point.weight, ← exp_add, ← exp_sum, ← exp_add,deg,
      mul_add,add_assoc,sumArch,sumArch,
      Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun w _↦by rw [mult_val];unfold a r;ring
  simp_rw [cell]
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod
    (f:=fun (_:InfinitePlace K) x↦exp (2*a*x - r*(exp x)^2))]
  rw [Finset.prod_const,Finset.card_univ,log_integral ha hr,mul_div_assoc,mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add,infFactor,mul_right_comm (exp (C K*s)),
    ← exp_add]
  congr 2
  rw [← copies,copies_eq]
  unfold c a r C offset d
  have:=k_pos K
  field_simp;ring
open Classical in
lemma cell_charge (J:FI K) {s:ℝ} (hs:0<s) :
    (∫⁻ y:Y K,ep (s*Point.b ⟨J,y⟩)*Point.W ⟨J,y⟩) =
      if 1≤J then ENNReal.ofReal (infFactor K s)*ep (s*mass J) else 0:=by
  simp only [Point.W]
  split
  · have hi:Integrable (fun y↦exp (s*deg J y)*Point.weight y):=by
      by_contra hn
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
        ((cell_mellin K J hs).symm.trans (integral_undef hn))
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp
omit [IsGalois ℚ K] in
lemma tsum_entire (f:FI K→ℝ≥0∞) :
    (∑' J, {J:FI K | 1≤J}.indicator f J) =
      ∑' I:II K,f (entire I).val:=by
  rw [← tsum_subtype]
  exact (entire.tsum_eq (fun J↦f J.val)).symm
lemma moment_mellin {s:ℝ} (hs:0<s) :
    moment K s=ENNReal.ofReal (infFactor K s) *
      ∑' I:II K,ep (-s*log (Ideal.absNorm I.val)):=by
  classical
  rw [moment,lintegral_charge K (show Measurable (fun t↦ep (s*t)) by unfold ep;fun_prop),
    Point.integrate
      ((continuous_ep.measurable.fun_comp
        (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W)]
  simp_rw [cell_charge K _ hs]
  refine (tsum_entire K (fun J↦ENNReal.ofReal (infFactor K s) *
    ep (s*mass J))).trans ?_
  simp_rw [entire_mass,mul_neg,neg_mul,ENNReal.tsum_mul_left]
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open DirSeries PNT NumberField Real
open scoped ENNReal
variable (K:Type*) [Field K]
def coeff (q:PP):ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p*(gfac K q.p:ℝ) else 0
def von (q:PP):=coeff K q*logp q.p
def lc (q:PP):=coeff K q/q.k
def logits:=total (fun q↦(lc K q:ℂ))
def pitch:=total (fun q↦(von K q:ℂ))
lemma coeff_nonneg (q:PP):0≤coeff K q:=by unfold coeff;split <;> positivity
lemma von_nonneg (q:PP):0≤von K q:=mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q:PP):0≤lc K q:=div_nonneg (coeff_nonneg K q) (by positivity)
lemma coeff_rat (q:PP):coeff ℚ q=1:=by simp [coeff,ffac_rat,gfac_rat]
lemma diff_lc :
    DirSeries.diff (fun q↦(lc K q:ℂ))=fun q↦(von K q:ℂ):=by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  (unfold von lc PP.y;have h:=q.k_pos;field_simp)
variable [NumberField K] [IsGalois ℚ K] {σ:ℝ}
lemma coeff_le (q:PP):coeff K q≤d K:=by
  unfold coeff
  split
  · (unfold d;rw [← factor_count K q.p];push_cast;exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast efac_pos K q.p))
  exact (d_pos K).le
lemma abs_lc (hs:1<σ):Abs (fun q↦(lc K q:ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q↦by
    rw [Complex.norm_real,Real.norm_of_nonneg (lc_nonneg K q)]
    exact (div_le_self (coeff_nonneg K q) (show (1:ℝ)≤q.k by exact_mod_cast q.k_pos)).trans (coeff_le K q)
lemma abs_von (hs:1<σ):Abs (fun q↦(von K q:ℂ)) σ:=by
  obtain ⟨τ,hτ,hτ'⟩:=exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'
lemma deriv_logits {s:ℂ} (hs:1<s.re) :
    HasDerivAt (logits K) (-pitch K s) s:=by
  obtain ⟨τ,hτ,hτ'⟩:=exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'
lemma sum_real_logits (hs:1<σ) :
    HasSum (fun q↦lc K q*exp (-σ*q.y)) (logits K σ).re ∧
      ((logits K σ).re:ℂ)=logits K σ:=by
  have hσ:1<(σ:ℂ).re:=hs
  have h:HasSum (fun q↦((lc K q*exp (-σ*q.y):ℝ):ℂ)) (logits K σ):=by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr:=Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr,(Complex.hasSum_ofReal.mpr hr).unique h⟩
lemma logits_anti {τ:ℝ} (hs:1<σ) (hle:σ≤τ) :
    (logits K τ).re≤(logits K σ).re:=by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by (gcongr <;> linarith [q.y_pos]))) (lc_nonneg K q)
private def weight (σ:ℝ) (p:Nat.Primes):=exp (-σ*(ffac K p*logp p))
private lemma weight_lt (hs:1<σ) (p:Nat.Primes):weight K σ p<1 :=
  exp_lt_one_iff.mpr (by exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (mul_pos (by exact_mod_cast ffac_pos K p) (logp_pos p)))
private lemma atom_logits (hs:1<σ) (p:Nat.Primes) :
    HasSum (fun n:ℕ+ ↦ lc K (p,n)*exp (-σ*PP.y (p,n)))
      (gfac K p * -log (1-weight K σ p)):=by
  have hf:=ffac_pos K p
  let i (n:ℕ):ℕ+ := ⟨ffac K p*(n+1),by positivity⟩
  have hi:Function.Injective i:=by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [lc,coeff,PP.y,PP.p,PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight K σ p| < 1:=by
      rw [weight,abs_of_pos (exp_pos _)]
      exact weight_lt K hs p
    refine ((hasSum_pow_div_log_of_abs_lt_one hlt).mul_left _).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i,weight, ← exp_nat_mul]
    field_simp
  · rw [ite_eq_right,zero_div,zero_mul]
    rintro ⟨(_|n),h⟩
    · simp at h
    · exact hx ⟨n,Subtype.ext h.symm⟩
private lemma pr_logits (hs:1<σ) :
    HasSum (fun i:Pr K ↦ -log (1-weight K σ i.1)) (logits K σ).re:=by
  have:=finite_over K
  have h:HasSum (fun p ↦ ∑' _:Over K p, -log (1-weight K σ p)) (logits K σ).re:=by
    refine (sum_real_logits K hs).1.prod_fiberwise fun p ↦ ?_
    rw [tsum_const,nsmul_eq_mul,Nat.card_coe_set_eq]
    exact atom_logits K hs p
  have hsum:Summable (fun i:Pr K ↦ -log (1-weight K σ i.1)):=by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _↦summable_of_hasFiniteSupport (Set.toFinite _),h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt K hs i.1).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum
local instance rinst8a4858c2:rankInstanceType (@iiCancel) := @iiCancel
lemma moment_form (hs:1<σ) :
    moment K σ=ENNReal.ofReal (infFactor K σ*exp (logits K σ).re):=by
  have hs':=lt_trans zero_lt_one hs
  rw [moment_mellin K hs',ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i:II K):(Ideal.absNorm i.val:ℝ)≠0:=by
    rw [Ne,Nat.cast_eq_zero,Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ:II K →* ℝ≥0∞ := {
    toFun i:=ep (-σ*log (Ideal.absNorm i.val))
    map_one':=by simp [ep]
    map_mul' i j:=by
      rw [Submonoid.coe_mul,map_mul,Nat.cast_mul,log_mul (nz i) (nz j),mul_add,ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h:=(pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _↦(exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw:χ ((factorization K).g i)=ENNReal.ofReal (weight K σ i.1):=by
    change ep (-σ*log (Ideal.absNorm i.2.val))=_
    rw [norm_over K,Nat.cast_pow,log_pow]
    rfl
  have hl:=weight_lt K hs i.1
  have hp:0≤weight K σ i.1:=(exp_pos _).le
  have hg:=hasSum_geometric_of_lt_one hp hl
  rw [exp_neg,exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _↦pow_nonneg hp _) hg.summable]
  simp_rw [hw,ENNReal.ofReal_pow hp]
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
def cut (μ:Measure ℝ) (S:Set ℝ) (s:ℝ) :=
  ∫⁻ t in S,ep (s*t) ∂μ
lemma cut_add (μ ν:Measure ℝ) (S) (s) :
    cut (μ+ν) S s=cut μ S s+cut ν S s:=by
  simp [cut]
lemma cut_neg {s:ℝ} (h:0<s) :
    cut volume (Iic 0) s=ENNReal.ofReal s⁻¹:=by
  unfold cut ep
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic h _)
    (Eventually.of_forall fun _↦(exp_pos _).le),integral_exp_mul_Iic h]
  simp
lemma cut_pos {s:ℝ} (h:1<s) :
    cut volume (Ici 0) (1-s)=ENNReal.ofReal (s-1)⁻¹:=by
  have h':1 - s<0:=by linarith
  unfold cut ep
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h' _)
      (Eventually.of_forall fun _↦(exp_pos _).le),
    integral_exp_mul_Ioi h',mul_zero,exp_zero, ← neg_div_neg_eq,neg_neg,neg_sub,one_div]
variable (K:Type*) [Field K] [NumberField K]
lemma cut_reflect (s:ℝ) :
    cut (haar K+charge K) (Iic 0) s=cut (haar K+charge K) (Ici 0) (1-s):=by
  unfold cut
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    reflect K ((by unfold ep;fun_prop:Measurable (fun t↦ep (s*t))).indicator measurableSet_Iic)]
  congr 1;funext t
  by_cases ht:0≤t
  · simp only [indicator_of_mem (show -t∈Iic 0 by simpa),
      indicator_of_mem (show t∈Ici 0 by simpa), ← ep_add]
    congr 1;ring
  · simp [ht]
lemma cut_haar (h:moment K 2 < ⊤) (S) (s) :
    cut (haar K) S s=ENNReal.ofReal (pole K)*cut volume S s:=by
  simp [cut,haar_eq K h]
lemma moment_reflect (h:moment K 2 < ⊤) {s} (hs:1<s) :
    moment K s=ENNReal.ofReal (pole K)*ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s+cut (charge K) (Ici 0) (1-s)):=by
  have h0:0<s:=by positivity
  have h1:0<s-1:=by positivity
  have h2:=cut_reflect K s
  rw [cut_add,cut_add,cut_haar K h,cut_haar K h,cut_neg h0,cut_pos hs] at h2
  rw [show (s-1)⁻¹=s⁻¹+(s*(s-1))⁻¹ by field_simp;ring,
    ENNReal.ofReal_add (by positivity) (by positivity),mul_add,add_assoc] at h2
  have h3:=(ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mp h2
  have hp:moment K s=cut (charge K) (Iic 0) s+cut (charge K) (Ici 0) s:=by
    have:NullSingletonClass (charge K):=⟨charge_atomless K h⟩
    unfold cut moment
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  rw [hp,h3]
  ac_rfl
def ray:=complexMGF id ((charge K).restrict (Ici 0))
def xi (s:ℂ):=(pole K:ℂ)+s*(s-1)*(ray K s+ray K (1-s))
lemma xi_symm (s:ℂ):xi K (1-s)=xi K s:=by
  rw [xi,xi,sub_sub_cancel];ring
lemma xi_one:xi K 1=pole K:=by simp [xi]
lemma cut_le_moment {s t:ℝ} (h:s≤t) :
    cut (charge K) (Ici 0) s ≤ moment K t:=by
  refine le_trans (b:=cut (charge K) (Ici 0) t)
    (lintegral_mono_ae ?_) (setLIntegral_le_lintegral ..)
  exact ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
    ep_mono (mul_le_mul_of_nonneg_right h hx)
lemma mgf_eq_cut (s:ℝ) :
    mgf id ((charge K).restrict (Ici 0)) s=(cut (charge K) (Ici 0) s).toReal:=by
  rw [mgf,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _↦(exp_pos _).le)
    (by fun_prop)]
  rfl
lemma ray_real (s:ℝ):ray K s=(cut (charge K) (Ici 0) s).toReal:=by
  rw [ray,complexMGF_ofReal,mgf_eq_cut]
lemma ray_bound {s:ℂ} {x:ℝ} (h:s.re≤x) (hx:moment K x < ⊤) :
    ‖ray K s‖ ≤ (moment K x).toReal:=by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [mgf_eq_cut]
  exact ENNReal.toReal_mono hx.ne (cut_le_moment K h)
def FinMoments:=∀ s,1<s→moment K s < ⊤
lemma entire_ray (h:FinMoments K):Differentiable ℂ (ray K):=by
  intro s
  refine (analyticAt_complexMGF ?_).differentiableAt
  have hI:integrableExpSet id ((charge K).restrict (Ici 0))=univ:=by
    refine eq_univ_of_forall fun x↦⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _↦(exp_pos _).le)]
    exact (cut_le_moment K (le_max_left x 2)).trans_lt (h _ (by norm_num))
  simp [hI]
lemma entire_xi (h:FinMoments K):Differentiable ℂ (xi K):=by
  have:=entire_ray K h
  unfold xi;fun_prop
lemma xi_real (h:FinMoments K) {s:ℝ} (hs:1<s) :
    xi K s = ↑(s*(s-1)*(moment K s).toReal):=by
  rw [xi, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ray_real,ray_real]
  norm_cast
  rw [moment_reflect K (h 2 (by norm_num)) hs]
  have hp:0<s*(s-1):=by positivity
  have h1:=((cut_le_moment K (le_refl s)).trans_lt (h s hs)).ne
  have h2:=((cut_le_moment K (show 1-s ≤ s by linarith)).trans_lt (h s hs)).ne
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0≤pole K from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity)]
  grind
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Filter Set
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
lemma moments:FinMoments K:=by
  intro s hs;rw [moment_form K hs];exact ENNReal.ofReal_lt_top
lemma moment_pos {s:ℝ} (hs:1<s):0 < moment K s:=by
  rw [moment_form K hs]
  exact ENNReal.ofReal_pos.mpr
    (mul_pos (infFactor_pos K (by positivity)) (Real.exp_pos _))
lemma moment_real {s:ℝ} (hs:1<s) :
    (moment K s).toReal=infFactor K s*Real.exp (logits K s).re:=by
  rw [moment_form K hs,ENNReal.toReal_ofReal]
  exact mul_nonneg (infFactor_pos K (by positivity)).le (Real.exp_pos _).le
lemma pole_positive:0<pole K :=
  pole_pos K (moments K 2 (by norm_num)) (moment_pos K (by norm_num))
lemma xi_entire:Differentiable ℂ (xi K):=entire_xi K (moments K)
structure Jet (f:ℂ→ℂ) (v s:ℂ):Prop where
  nz:f s≠0
  hd:HasDerivAt f (f s*v) s
namespace Jet
variable {f g:ℂ→ℂ} {s a b:ℂ}
lemma mul (hf:Jet f a s) (hg:Jet g b s):Jet (fun z↦f z*g z) (a+b) s :=
  ⟨mul_ne_zero hf.nz hg.nz,(hf.hd.mul hg.hd).congr_deriv (by ring)⟩
lemma const (c:ℂ) (hc:c≠0):Jet (fun _↦c) 0 s :=
  ⟨hc,(hasDerivAt_const s c).congr_deriv (by simp)⟩
lemma pow (hf:Jet f a s) (n:ℕ):Jet (fun z↦f z^n) (n*a) s:=by
  induction n with
  | zero=>simpa using const (s:=s) _ one_ne_zero
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf
lemma of_exp (hf:HasDerivAt f a s):Jet (fun z↦exp (f z)) a s :=
  ⟨exp_ne_zero _,hf.cexp⟩
lemma of_deriv (hf:HasDerivAt f a s) (hne:f s≠0):Jet f (a/f s) s :=
  ⟨hne,hf.congr_deriv (by field_simp)⟩
lemma congr (hf:Jet f a s) (e:g =ᶠ[𝓝 s] f):Jet g a s :=
  ⟨e.self_of_nhds.trans_ne hf.nz,by rw [e.self_of_nhds];exact hf.hd.congr_of_eventuallyEq e⟩
lemma logDeriv_eq (hf:Jet f a s):logDeriv f s=a:=by
  rw [logDeriv_apply,hf.hd.deriv,div_eq_iff hf.nz,mul_comm]
end Jet
def regular (s:ℂ) :=
  s*(exp (C K*s)*(Gamma (s/k K)/2)^copies K)
variable {s:ℂ}
lemma regular_jet (hs:0<s.re) :
    Jet (regular K) (1/s+(C K+d K/2*digamma (s/k K))) s:=by
  have hsn:s≠0:=fun e↦(by simp [e] at hs)
  have hsk:0<(s/(k K:ℂ)).re:=by
    simp
    exact div_pos hs (k_pos K)
  refine (Jet.of_deriv (hasDerivAt_id' s) hsn).mul (Jet.mul ?_ ?_)
  · exact Jet.of_exp (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _))
  have hd:=differentiableAt_Gamma (s/k K) fun m e↦by
    rw [e,neg_re,natCast_re] at hsk
    linarith
  have hn:=Gamma_ne_zero_of_re_pos hsk
  have h:=hd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const (k K:ℂ))
  have hk:(k K:ℂ)≠0:=by exact_mod_cast (k_pos K).ne'
  have hc:=congrArg ofReal (copies_eq K)
  push_cast at hc
  convert! (Jet.of_deriv (h.div_const 2) (div_ne_zero hn (by norm_num))).pow (copies K) using 1
  rw [digamma_def,logDeriv_apply,hc]
  simp only [Function.comp_apply]
  field_simp
def form (s:ℂ) :=
  regular K s*(s - 1)*exp (logits K s)
def formGrad (s:ℂ) :=
  1/s+(C K+d K/2*digamma (s/k K))+1/(s-1) - pitch K s
lemma form_jet (hs:1<s.re) :
    Jet (form K) (formGrad K s) s:=by
  have hne:s≠1:=fun e↦(by simp [e] at hs)
  exact ((regular_jet K (by positivity)).mul (Jet.of_deriv
    ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hne))).mul (Jet.of_exp (deriv_logits K hs))
lemma axis_freq (P:ℂ→Prop) (x:ℝ) (h:∀ y:ℝ,x<y→P y) :
    ∃ᶠ s in 𝓝[≠] (x:ℂ),P s:=by
  have ht:Tendsto ofReal (𝓝[>] x) (𝓝[≠] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono (fun _ hy↦ofReal_injective.ne (ne_of_gt hy))⟩
  intro hn
  obtain ⟨y,hy,hny⟩:=((eventually_mem_nhdsWithin).and (ht.eventually hn)).exists
  exact hny (h y hy)
lemma formula (hs:1<s.re):xi K s=form K s:=by
  have hd:DifferentiableOn ℂ (form K) {z | 1<z.re} :=
    fun z hz↦(form_jet K hz).hd.differentiableAt.differentiableWithinAt
  have h2:1<((2:ℝ):ℂ).re:=by norm_num
  refine ((xi_entire K).differentiableOn.analyticOnNhd
    (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq
      (hd.analyticOnNhd (DirSeries.half_open 1)) (DirSeries.half_conn 1)
      (z₀:=((2:ℝ):ℂ)) h2 (axis_freq _ 2 ?_) hs
  intro y hy
  have hy':1<y:=by linarith
  rw [xi_real K (moments K) hy',moment_real K hy',infFactor,form,regular]
  push_cast
  rw [(sum_real_logits K hy').2, ← Gamma_ofReal]
  push_cast
  ac_rfl
lemma xi_jet (hs:1<s.re):Jet (xi K) (formGrad K s) s :=
  (form_jet K hs).congr (by
    filter_upwards [(DirSeries.half_open 1).mem_nhds hs] with z hz using formula K hz)
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Filter DirSeries
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
private def raw (s:ℂ):=exp (logits K s)
private lemma log_sum (s:ℂ) (hs:1<s.re) :
    HasSum (fun q↦lc K q*Real.exp (-s.re*q.y)*Real.cos (s.im*q.y))
      (logits K s).re :=
  (Complex.hasSum_re (abs_lc K hs).hasSum).congr_fun (fun q↦by
    simp [term,Complex.exp_re,mul_assoc])
private lemma three (x:ℝ) (hx:0<x) (z:ℂ) (hz:z.re=1) :
    1 ≤ ‖raw K (1+x)‖ ^ 3 * ‖raw K (z+x)‖ ^ 4 * ‖raw K (2*z-1+x)‖ := by
  have hp:1<1+x:=by linarith
  have hz':(2*z-1).re=1:=by norm_num [hz]
  have h:=(((log_sum K (1+x) (by simpa)).mul_left 3).add
    ((log_sum K (z+x) (by simpa [hz])).mul_left 4)).add
    (log_sum K (2*z-1+x) (by rwa [add_re,hz',ofReal_re]))
  simp only [raw,norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.one_le_exp_iff,Nat.cast_ofNat]
  refine hasSum_le ?_ hasSum_zero h
  intro q
  simp only [add_re,hz',hz,one_re,ofReal_re]
  simp
  rw [mul_assoc (2:ℝ),Real.cos_two_mul]
  linarith only [mul_nonneg (mul_nonneg (lc_nonneg K q) (Real.exp_pos ((-x + -1)*q.y)).le) (sq_nonneg (1+Real.cos (z.im*q.y)))]
private def filled (s:ℂ):=xi K s/regular K s
private lemma filled_diff {s:ℂ} (hs:0<s.re):DifferentiableAt ℂ (filled K) s :=
  (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz
private lemma filled_val {s:ℂ} (hs:1<s.re) :
    filled K s=(s-1)*raw K s:=by
  rw [filled,formula K hs,form,mul_assoc,
    mul_div_cancel_left₀ _ (regular_jet K (by positivity)).nz]
  rfl
lemma edge_nonzero {z:ℂ} (hz:z.re=1):xi K z≠0:=by
  intro hz0
  let w:=2*z-1
  have hw:w.re=1:=by norm_num [w,hz]
  have hn:z-1≠0:=by
    intro e
    rw [sub_eq_zero.mp e,xi_one] at hz0
    exact (pole_positive K).ne' (by exact_mod_cast hz0)
  have hn':w-1≠0:=by
    rw [show w-1=2*(z-1) by unfold w;ring]
    exact mul_ne_zero (by norm_num) hn
  have ht:Tendsto (fun x:ℝ↦x) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht':Tendsto ofReal (𝓝[>] 0) (𝓝 0):=by simpa using ht.ofReal
  have ht'':Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
    exact ofReal_ne_zero.mpr hx.ne'
  have ha (u:ℂ):Tendsto (fun x:ℝ↦u+x) (𝓝[>] 0) (𝓝 u) :=
    by simpa using ht'.const_add u
  have slope:=hasDerivAt_iff_tendsto_slope_zero.mp
    (filled_diff K (s:=z) (by positivity)).hasDerivAt
  simp only [show filled K z=0 by simp [filled,hz0],sub_zero,smul_eq_mul] at slope
  have left:=(((ha z).sub_const 1).norm.pow 4).mul ((ha w).sub_const 1).norm
  have hb (u:ℂ) (hu:0<u.re) :=
    ((filled_diff K hu).continuousAt.tendsto.comp (ha u)).norm
  have right:=ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
    (hb w (by positivity)))
  rw [zero_mul] at right
  have hp:0 < ‖z-1‖ ^ 4 * ‖w-1‖ := by positivity
  refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  simp only [Function.comp_apply]
  have hv (u:ℂ) (hu:u.re=1) :=
    filled_val K (s:=u+x) (by simpa [hu])
  rw [hv z hz,hv w hw,hv 1 one_re,add_sub_cancel_left]
  simp only [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hx.le]
  exact (le_mul_of_one_le_right (by positivity) (three K x hx z hz)).trans
    (le_of_eq (by unfold w;field_simp))
lemma zeros_strip {z:ℂ} (hz:xi K z=0):z.re∈Set.Ioo (0:ℝ) 1:=by
  have h {s:ℂ} (hs:xi K s=0):s.re<1:=by
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · exact edge_nonzero K he.symm hs
    · exact (xi_jet K hl).nz hs
  have h':=h ((xi_symm K z).trans hz)
  rw [sub_re,one_re] at h'
  exact ⟨by linarith,h hz⟩
local instance rinst1a9e0244:rankInstanceType (@ratGal) := @ratGal
lemma d_rat:d ℚ=1:=by simp [d]
lemma core_bound (s:ℂ) {x:ℝ} (hx:1<x) (hs:s.re≤x) (hs':1-s.re≤x) :
    ‖xi K s - pole K‖ ≤ ‖s‖ * ‖s-1‖ * ((moment K x).toReal+(moment K x).toReal):=by
  rw [xi,add_sub_cancel_left,norm_mul,norm_mul]
  gcongr
  exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
    (ray_bound K (by simpa using hs') (moments K x hx)))
lemma rdLog_rat:rdLog ℚ=0:=by simp [rdLog]
private lemma ratio :
    Real.pi*(moment ℚ 4).toReal≤(moment ℚ 2).toReal:=by
  rw [moment_real ℚ (s:=4) (by norm_num),moment_real ℚ (s:=2) (by norm_num),
    ← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
    (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
  have he:Real.pi*Real.exp (C ℚ*4)=Real.exp (C ℚ*2):=by
    nth_rw 1 [← Real.exp_log Real.pi_pos]
    rw [← Real.exp_add]
    congr 1
    simp [C,d_rat,k_rat,rdLog_rat]
    ring
  rw [infFactor,infFactor, ← mul_assoc,he]
  norm_num [k_rat,Real.Gamma_two]
lemma no_real_zero (s:ℝ):xi ℚ s≠0:=by
  intro h
  obtain ⟨hs:0<s,hs':s<1⟩:=zeros_strip ℚ h
  have hx:(1:ℝ)<4:=by norm_num
  have h₁:=core_bound ℚ s hx (by rw [ofReal_re];linarith) (by rw [ofReal_re];linarith)
  rw [h,zero_sub,norm_neg, ← ofReal_one, ← ofReal_sub] at h₁
  simp only [norm_real,Real.norm_eq_abs] at h₁
  have h₂:=core_bound ℚ ((2:ℝ):ℂ) hx (by norm_num) (by norm_num)
  rw [xi_real ℚ (moments ℚ) (by norm_num), ← ofReal_one, ← ofReal_sub, ← ofReal_sub] at h₂
  simp only [norm_real,Real.norm_eq_abs] at h₂
  have : |s| * |s-1| ≤ 1:=by (rw [abs_of_pos hs,abs_of_neg (by linarith:s-1<0)];nlinarith [sq_nonneg s])
  have hpos:0<(moment ℚ 4).toReal :=
    ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
  replace h₁:=h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
  norm_num at h₂
  (simp only [abs_le,abs_lt] at *; nlinarith [ratio,Real.pi_gt_three,h₁,h₂,hpos,Real.pi - 3])
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
def bill (j:ℕ):ℝ:=(j+1:ℝ)*2^j
lemma le_bill (j:ℕ):(2:ℝ)^j≤bill j:=by (simp only [bill] at *; bound)
lemma one_le_bill (j:ℕ):1≤bill j :=
  (one_le_pow₀ (by norm_num)).trans (le_bill j)
private lemma fac (j:ℕ) :
    Gamma (((2:ℝ)^(j+2))+1)≤exp (8*bill j):=by
  let n:=2^(j+2)
  have hn:(n:ℝ)=2^(j+2):=by simp [n]
  rw [← hn,Gamma_nat_eq_factorial]
  calc
    _≤(n:ℝ)^n:=by exact_mod_cast Nat.factorial_le_pow n
    _≤exp (j+2)^n:=by
      gcongr
      rw [hn, ← Nat.cast_ofNat (R:=ℝ) (n:=2)]
      simpa [← exp_nat_mul] using
        pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num)
          (show 2≤exp 1 by linarith [Real.add_one_le_exp 1]) (j+2)
    _≤_:=by rw [← exp_nat_mul,hn,exp_le_exp];(rw [pow_add];unfold bill;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show (0:ℝ)≤2^j by positivity),show (0:ℝ)≤2^j by positivity])
private lemma moment_bound :
    ∃ A:ℝ,0≤A ∧ ∀ j:ℕ, ∃ x:ℝ,4*2^j+1≤x ∧
      (moment K x).toReal≤exp (A*bill j):=by
  refine ⟨|C K| * 10+copies K*8 + |(logits K 2).re|, by positivity,fun j ↦ ?_⟩
  have hj:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
  let x:=((2:ℝ)^(j+2)+1)*k K
  have hlo:4*2^j+1≤x:=by (unfold x;rw [pow_add];rcases k_cases K with e|e <;>rw [e] <;>push_cast <;>linarith)
  have hhi:x≤10*bill j:=by (unfold x;rw [pow_add];rcases k_cases K with e|e <;>rw [e] <;>push_cast <;>linarith [le_bill j])
  refine ⟨x,hlo,?_⟩
  rw [moment_real K (by linarith),infFactor,
    show x/k K=2^(j+2)+1 from mul_div_cancel_right₀ _ (k_pos K).ne']
  have hp:0<Gamma (((2:ℝ)^(j+2))+1):=Gamma_pos_of_pos (by positivity)
  calc
    _≤exp (|C K| * (10*bill j))*exp (8*bill j)^copies K *
        exp (|(logits K 2).re| * bill j):=by
      gcongr
      · grind
      · linarith [fac j]
      · have h:=logits_anti K (by norm_num) (show 2≤x by linarith)
        norm_num at h
        (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith [one_le_bill j])
    _≤_:=by rw [← exp_nat_mul, ← exp_add, ← exp_add,exp_le_exp];linarith
lemma growth:∃ C:ℝ,0<C ∧ ∀ (j:ℕ) (s:ℂ), ‖s‖ ≤ 4*2^j →
    ‖xi K s‖ ≤ exp (C*bill j):=by
  obtain ⟨A,hA,h⟩:=moment_bound K
  have hp:=pole_positive K
  refine ⟨A+8+(pole K+2),by positivity,fun j s hs ↦ ?_⟩
  obtain ⟨x,hx,hm⟩:=h j
  have hj:=one_le_bill j
  have hi:=le_bill j
  have hs' : ‖s-1‖ ≤ ‖s‖ + 1:=by simpa using norm_sub_le s 1
  have hB:=Real.add_one_le_exp (4*bill j)
  have he:=core_bound K s (x:=x) (by linarith [show (0:ℝ)<2^j by positivity])
    (by linarith [Complex.re_le_norm s]) (by linarith [(abs_le.mp (Complex.abs_re_le_norm s)).1])
  have he' : ‖xi K s - pole K‖ ≤ 2*exp ((A+8)*bill j):=by
    calc
      _≤exp (4*bill j)*exp (4*bill j)*(exp (A*bill j)+exp (A*bill j)) :=
        he.trans (by gcongr <;> linarith)
      _=_:=by rw [← two_mul,mul_left_comm _ 2, ← exp_add, ← exp_add];ring_nf
  have h1:1≤exp ((A+8)*bill j):=Real.one_le_exp_iff.mpr (by positivity)
  have h2:pole K+2≤exp ((pole K+2)*bill j):=by
    nlinarith [Real.add_one_le_exp ((pole K+2)*bill j)]
  have ht:=norm_add_le (xi K s - pole K) (pole K)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  rw [add_mul,exp_add]
  nlinarith
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Metric Filter Set
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
def normxi (s:ℂ):=xi K s/pole K
abbrev Spectrum:=Σ z:ℂ,Fin (analyticOrderNatAt (normxi K) z)
lemma pole_ne:(pole K:ℂ)≠0:=by exact_mod_cast (pole_positive K).ne'
lemma normxi_entire:Differentiable ℂ (normxi K) :=
  (xi_entire K).div_const _
lemma normxi_zero:normxi K 0=1:=by
  rw [normxi, ← xi_symm,sub_zero,xi_one,div_self (pole_ne K)]
lemma order_cast (z:ℂ) :
    (analyticOrderNatAt (normxi K) z:ℕ∞)=analyticOrderAt (normxi K) z:=by
  apply ENat.natCast_toNat
  intro h
  have h0:=(AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    (normxi_entire K).analyticAt).mp h
  have h1:=normxi_zero K
  rw [h0] at h1
  simp at h1
variable {K}
namespace Spectrum
variable (w:Spectrum K)
abbrev z:=w.1
lemma root:xi K w.z=0:=by
  have h:analyticOrderAt (normxi K) w.z≠0:=by
    rw [← order_cast]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) w.2.isLt).ne'
  have hz:=(analyticOrderAt_ne_zero.mp h).2
  exact (div_eq_zero_iff.mp hz).resolve_right (pole_ne K)
lemma strip:w.z.re∈Ioo (0:ℝ) 1:=zeros_strip K w.root
lemma ne:w.z≠0:=fun e↦(by simpa [e] using w.strip.1)
def sheet (s:ℂ):=(s - w.z)/(-w.z)
omit [IsGalois ℚ K] in
lemma sheet_diff (s:ℂ):HasDerivAt w.sheet (1 / -w.z) s :=
  ((hasDerivAt_id' s).sub_const w.z).div_const _
omit [IsGalois ℚ K] in
lemma sheet_entire:Differentiable ℂ w.sheet:=fun s↦(w.sheet_diff s).differentiableAt
lemma sheet_nz {s:ℂ} (h:s≠w.z):w.sheet s≠0 :=
  div_ne_zero (sub_ne_zero.mpr h) (neg_ne_zero.mpr w.ne)
lemma sheet_order (s:ℂ):analyticOrderAt w.sheet s=if s=w.z then 1 else 0:=by
  split
  · apply (w.sheet_entire.analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [sheet, *]
    · rw [(w.sheet_diff s).deriv]
      exact div_ne_zero one_ne_zero (neg_ne_zero.mpr w.ne)
  · exact analyticOrderAt_eq_zero.mpr (.inr (w.sheet_nz ‹_›))
end Spectrum
def missing (S:Finset (Spectrum K)) (s:ℂ):ℕ∞ :=
  ∑ n,if (⟨s,n⟩:Spectrum K)∈S then 0 else 1
omit [IsGalois ℚ K] in
lemma missing_step {S:Finset (Spectrum K)} {w:Spectrum K}
    (h:w∉S) (s:ℂ) :
    missing S s=(if s=w.z then 1 else 0)+missing (insert w S) s:=by
  have h1:(if s=w.z then 1 else 0:ℕ∞) = ∑ n,if (⟨s,n⟩:Spectrum K)=w then 1 else 0:=by
    split
    · obtain ⟨z,n⟩:=w
      obtain rfl:s=z := ‹_›
      simp
    · symm;exact Finset.sum_eq_zero fun _ _↦ite_eq_right (fun e ↦ ‹¬ s=w.z› (congrArg Sigma.fst e))
  rw [h1,missing,missing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases e:(⟨s,n⟩:Spectrum K)=w <;> simp [e,h]
structure Residual (S:Finset (Spectrum K)) (g:ℂ→ℂ):Prop where
  hd:Differentiable ℂ g
  factor (s):normxi K s=(∏ w∈S,w.sheet s)*g s
  ord (s):analyticOrderAt g s=missing S s
lemma peel (S:Finset (Spectrum K)):∃ g,Residual S g:=by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨normxi K,normxi_entire K,by simp,by simp [missing,order_cast]⟩
  | @insert w S hw ih =>
    obtain ⟨g,hg⟩:=ih
    have hz:g w.z=0:=by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      rw [hg.ord,missing_step hw];simp
    let f (s) := -w.z*dslope g w.z s
    have hd:Differentiable ℂ f :=
      (differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        hg.hd.differentiableOn)).const_mul _
    have he:g=w.sheet*f:=by
      funext s
      unfold f
      rw [Pi.mul_apply,Spectrum.sheet, ← mul_assoc,div_mul_cancel₀ _ (neg_ne_zero.mpr w.ne)]
      exact (show _ from (sub_smul_dslope g w.z s).trans (by rw [hz,sub_zero])).symm
    refine ⟨f,hd,fun s ↦ ?_,fun s ↦ ?_⟩
    · rw [hg.factor,Finset.prod_insert hw,he,Pi.mul_apply];ac_rfl
    · have h:=(hg.ord s).trans (missing_step hw s)
      rw [he,analyticOrderAt_mul (w.sheet_entire.analyticAt s) (hd.analyticAt s),w.sheet_order] at h
      split at h <;> simpa using h
variable {S:Finset (Spectrum K)} {g:ℂ→ℂ}
lemma Residual.zero (h:Residual S g):g 0=1:=by
  rw [← normxi_zero K,h.factor,Finset.prod_eq_one,one_mul]
  intro w _
  rw [Spectrum.sheet,zero_sub,div_self (neg_ne_zero.mpr w.ne)]
variable (K)
lemma peel_bound:∃ C:ℝ,0<C ∧ ∀ (j:ℕ) (S:Finset (Spectrum K)) (g:ℂ→ℂ),
    (∀ w∈S, ‖w.z‖ ≤ 2^j)→Residual S g →
    (S.card:ℝ)≤C*bill j ∧
      ∀ s, ‖s‖ ≤ 2^j → ‖g s‖ ≤ Real.exp (C*bill j):=by
  obtain ⟨A,hA,h⟩:=growth K
  let D := |Real.log (pole K)|
  let C:=A+D
  have hp:=pole_positive K
  have hD:0≤D:=abs_nonneg _
  refine ⟨C,add_pos_of_pos_of_nonneg hA hD,fun j S g hS hg ↦ ?_⟩
  have hj:=one_le_bill j
  have hx:0<(2:ℝ)^j:=by positivity
  have hnorm (z) (hz : ‖z‖ = 4*2^j) : ‖normxi K z‖ ≤ Real.exp (C*bill j):=by
    rw [normxi,norm_div,norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
    refine (h j z hz.le).trans ?_
    rw [← Real.exp_log hp, ← Real.exp_add,Real.exp_le_exp]
    (have v:=le_mul_of_one_le_right hD hj;unfold C D at *;linarith [neg_le_abs (Real.log (pole K))])
  have hb (s:ℂ) (hs : ‖s‖ ≤ 2^j) :
      ‖g s‖ ≤ Real.exp (C*bill j - S.card):=by
    refine norm_le_of_forall_mem_frontier_norm_le (U:=ball 0 (4*2^j)) isBounded_ball
      hg.hd.diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (by linarith)))
    rw [frontier_ball _ (by positivity)]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ (hnorm z hz)
    rw [hg.factor,norm_mul,norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_one (S.card:ℝ),Real.exp_nat_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _↦(Real.exp_pos _).le) fun w hw ↦ ?_
    refine Real.exp_one_lt_d9.le.trans ?_
    rw [Spectrum.sheet,norm_div,norm_neg,le_div_iff₀ (norm_pos_iff.mpr w.ne)]
    linarith [norm_sub_norm_le z w.z,hS w hw]
  constructor
  · have h0:=hb 0 (by simp)
    rw [hg.zero,norm_one,Real.one_le_exp_iff] at h0
    exact sub_nonneg.mp h0
  · intro s hs
    exact (hb s hs).trans (Real.exp_le_exp.mpr (by norm_num))
lemma spectrum_finite (j:ℕ):{w:Spectrum K | ‖w.z‖ ≤ 2^j}.Finite:=by
  by_contra hinf
  obtain ⟨C,_,h⟩:=peel_bound K
  obtain ⟨n,hn⟩:=exists_nat_gt (C*bill j)
  obtain ⟨S,hS,rfl⟩:=Set.Infinite.exists_subset_card_eq hinf n
  obtain ⟨g,hg⟩:=peel S
  exact hn.not_ge (h j S g (fun _ hw↦hS hw) hg).1
def packet (j:ℕ):=(spectrum_finite K j).toFinset
variable {K}
@[simp] lemma mem_packet {j:ℕ} {w:Spectrum K} :
    w∈packet K j ↔ ‖w.z‖ ≤ 2^j:=Finite.mem_toFinset _
lemma Residual.nz {j:ℕ} (h:Residual (packet K j) g) (s:ℂ) (hs : ‖s‖ ≤ 2^j) :
    g s≠0:=by
  intro he
  have ho:=analyticOrderAt_ne_zero.mpr ⟨h.hd.analyticAt s,he⟩
  rw [h.ord] at ho
  simp [missing,Spectrum.z,hs] at ho
variable (K)
lemma packet_top:Tendsto (packet K) atTop atTop:=by
  refine tendsto_atTop.mpr fun S ↦ ?_
  exact S.eventually_all.mpr fun w _↦by
    simp only [mem_packet]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)
lemma packet_card:∃ C:ℝ,0<C ∧ ∀ j,((packet K j).card:ℝ)≤C*bill j:=by
  obtain ⟨C,hC,h⟩:=peel_bound K
  refine ⟨C,hC,fun j ↦ ?_⟩
  obtain ⟨g,hg⟩:=peel (packet K j)
  exact (h _ _ _ (fun _ hw↦mem_packet.mp hw) hg).1
lemma countable_spectrum:Countable (Spectrum K):=by
  have:(Set.univ:Set (Spectrum K)).Countable:=by
    refine (Set.countable_iUnion (fun j↦(spectrum_finite K j).countable)).mono ?_
    intro w _
    obtain ⟨j,h⟩:=pow_unbounded_of_one_lt ‖w.z‖ (show (1:ℝ)<2 by norm_num)
    exact mem_iUnion.mpr ⟨j,h.le⟩
  exact Set.countable_univ_iff.mp this
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Set Filter
variable {K:Type*} [Field K] [NumberField K]
variable (w:Spectrum K)
namespace Spectrum
def h:=1 + ‖w.z‖
def mass:=1/(‖w.z‖ * ‖1-w.z‖)
lemma h_one:1≤w.h:=by unfold h;simp
lemma h_pos:0<w.h:=lt_of_lt_of_le zero_lt_one w.h_one
variable [IsGalois ℚ K]
lemma one_sub_ne:1 - w.z≠0 :=
  sub_ne_zero.mpr (fun e↦(by simpa [← e] using w.strip.2))
lemma mass_pos:0<w.mass :=
  one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))
end Spectrum
variable (K) [IsGalois ℚ K]
lemma mass_bound:∃ B:ℝ,0<B ∧ ∀ w:Spectrum K,w.mass*w.h^2≤B:=by
  obtain ⟨B,hB⟩:=((spectrum_finite K 1).image (fun w↦w.mass*w.h^2)).bddAbove
  refine ⟨max B 8,by positivity,fun w ↦ ?_⟩
  by_cases hw : ‖w.z‖ ≤ 2^1
  · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
  apply le_sup_of_le_right
  rw [Spectrum.mass,one_div,inv_mul_le_iff₀ (by have:=w.ne;have:=w.one_sub_ne;positivity)]
  have ht:=norm_sub_norm_le w.z 1
  rw [norm_sub_rev,norm_one] at ht
  (simp only [Spectrum.h] at *; nlinarith )
private lemma gap {a:ℝ} (ha:0<a) (ha':a≤1) :
    a≤4*(1 - (2:ℝ)^(-a)):=by
  rw [rpow_neg (by norm_num)]
  have h₁:(2:ℝ)^a≤2:=(rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) ha').trans
    (rpow_one _).le
  have h₂:log 2*a+1≤(2:ℝ)^a:=by
    rw [rpow_def_of_pos (by norm_num)]
    exact add_one_le_exp _
  have h₃:a*2^a≤4*(2^a - 1):=by nlinarith [Real.log_two_gt_d9]
  apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ)<2^a)
  rwa [mul_assoc,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
lemma weighted_mass :
    ∃ D:ℝ,0<D ∧ ∀ a:ℝ,0<a→a≤1 →
      ∀ S:Finset (Spectrum K), ∑ w∈S,w.mass*w.h^(1-a)≤D/a^2:=by
  obtain ⟨B,hB,hb⟩:=mass_bound K
  obtain ⟨C,hC,hc⟩:=packet_card K
  let F:=4*C*B
  have hF:0<F:=by unfold F;positivity
  refine ⟨F*16,by positivity,fun a ha ha' S ↦ ?_⟩
  let r:=(2:ℝ)^(-a)
  have hr:0<r:=by unfold r;positivity
  have hg:a≤4*(1-r):=gap ha ha'
  have block (n:ℕ) (T:Finset (Spectrum K)) (lo:∀ w∈T,2^n≤w.h)
      (hi:∀ w∈T,w.h<2^(n+1)) :
      ∑ w∈T,w.mass*w.h^(1-a)≤F*((n+1:ℝ)*r^n):=by
    have hT:T ⊆ packet K (n+1) :=
      fun w hw↦mem_packet.mpr (by (simp only [Spectrum.h] at *; linarith [hi w hw]))
    have hcard:=(Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n+1))
    apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ)<2^n)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _w∈T,B*r^n:=by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hrw:w.h^(-a)≤r^n:=by
          rw [show r^n=((2:ℝ)^n)^(-a) by
            rw [← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num)]]
          exact rpow_le_rpow_of_nonpos (by positivity) (lo w hw) (by linarith)
        rw [sub_eq_add_neg,rpow_add w.h_pos,rpow_one]
        (have q:=mul_le_mul_of_nonneg_left (lo w hw) (mul_nonneg w.mass_pos.le w.h_pos.le);have u:w.mass*w.h*2^n≤B:=(by linarith [hb w]);linarith [mul_le_mul u hrw (Real.rpow_pos_of_pos w.h_pos _).le hB.le])
      _=(T.card:ℝ)*(B*r^n):=by simp
      _≤_:=by
        have hh:(T.card:ℝ)≤4*C*(n+1)*2^n:=by (unfold bill at hcard;rw [pow_succ] at hcard;push_cast at hcard;linarith [mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) n)) (show (0:ℝ)≤2^n by positivity)])
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (by linarith)
  have blocks (n:ℕ) (T:Finset (Spectrum K)) (hi:∀ w∈T,w.h<2^n) :
      ∑ w∈T,w.mass*w.h^(1-a)≤F * ∑ j∈Finset.range n,(j+1:ℝ)*r^j:=by
    induction n generalizing T with
    | zero =>
      have:T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (hi w hw).not_ge (by simpa using w.h_one)
      simp [this]
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,
        ← Finset.sum_filter_add_sum_filter_not T (fun w↦w.h<2^n)]
      exact add_le_add (ih _ fun _ hw↦(Finset.mem_filter.mp hw).2)
        (block _ _ (fun _ hw↦not_lt.mp (Finset.mem_filter.mp hw).2)
          (fun w hw↦hi w (Finset.mem_filter.mp hw).1))
  obtain ⟨n,hn⟩:∃ n:ℕ, ∀ w∈S,w.h<2^n :=
    (S.eventually_all.mpr fun w _ ↦
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_gt_atTop w.h)).exists
  have hs:HasSum (fun j:ℕ↦(j+1:ℝ)*r^j) (1/(1-r)^2):=by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (by (rw [Real.norm_of_nonneg hr.le];linarith) : ‖r‖ < 1)
  refine (blocks n S hn).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  refine (hs.summable.sum_le_tsum _ (fun _ _↦by positivity)).trans ?_
  rw [hs.tsum_eq,div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith
lemma summable_weighted_mass {a:ℝ} (ha:0<a) (ha':a≤1) :
    Summable (fun w:Spectrum K↦w.mass*w.h^(1-a)) :=
  let ⟨_,_,h⟩:=weighted_mass K
  summable_of_sum_le (fun w↦mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')
lemma summable_mass:Summable (Spectrum.mass (K:=K)):=by
  simpa using summable_weighted_mass K zero_lt_one le_rfl
lemma summable_sqrt:Summable (fun w:Spectrum K↦w.mass * √w.h):=by
  simp only [Real.sqrt_eq_rpow]
  rw [show (1:ℝ)/2=1-1/2 from by norm_num]
  exact summable_weighted_mass K (by norm_num) (by norm_num)
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Metric Filter Set
open scoped Topology
lemma anchored {U:Set ℂ} (ho:IsOpen U) (hp:IsPreconnected U)
    {L g:ℂ→ℂ} {b:ℂ} (hb:b∈U)
    (h0:exp (L b)=g b)
    (hl:∀ z∈U,HasDerivAt L (logDeriv g z) z)
    (hg:∀ z∈U,DifferentiableAt ℂ g z)
    (hn:∀ z∈U,g z≠0) {z} (hz:z∈U):exp (L z)=g z:=by
  have hd (w) (hw:w∈U):HasDerivAt (fun w↦exp (L w)/g w) 0 w:=by
    refine ((hl w hw).cexp.div (hg w hw).hasDerivAt (hn w hw)).congr_deriv ?_
    rw [logDeriv_apply,mul_assoc,div_mul_cancel₀ _ (hn w hw),sub_self,zero_div]
  have h:=ho.is_const_of_deriv_eq_zero hp
    (fun w hw↦(hd w hw).differentiableAt.differentiableWithinAt) (fun w hw↦(hd w hw).deriv)
    hz hb
  rw [h0,div_self (hn b hb)] at h
  exact (div_eq_one_iff_eq (hn z hz)).mp h
private lemma slope {R M:ℝ} (hr:0<R) (hm:0<M)
    {g:ℂ→ℂ} (h0:g 0=1) (hd:Differentiable ℂ g)
    (hn:∀ z∈ball 0 R,g z≠0)
    (hb:∀ z∈ball 0 R, ‖g z‖ ≤ Real.exp M)
    {z:ℂ} (hz : ‖z‖ < R/4) :
    ‖logDeriv g z - logDeriv g 0‖ ≤
      (2*(4*M/(R/4)))/(R/4) * ‖z‖ := by
  have hd':DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨L,h0L,hl⟩:=hd'.isExactOn_ball.with_val_at 0 0
  have hdL:DifferentiableOn ℂ L (ball 0 R) :=
    fun w hw↦(hl w hw).differentiableAt.differentiableWithinAt
  have hmL:MapsTo L (ball 0 R) {x | x.re≤M}:=by
    intro w hw
    have he:=anchored isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
      (by simp [h0L,h0]) hl (fun w _↦hd w) hn hw
    exact Real.exp_le_exp.mp (by rw [← norm_exp,he];exact hb w hw)
  have hbL {w:ℂ} (hw : ‖w‖ < R/2) : ‖L w‖ ≤ 2*M:=by
    refine (borelCaratheodory_zero hm hdL hmL hr
      (mem_ball_zero_iff.mpr (by linarith)) h0L).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb' {w:ℂ} (hw : ‖w‖ < R/4) : ‖logDeriv g w‖ ≤ 4*M/(R/4):=by
    have hs {x} (hx:x∈ball w (R/4)) : ‖x‖ < R/2:=by
      rw [mem_ball,dist_eq_norm] at hx
      linarith [norm_sub_norm_le x w]
    rw [← (hl w (mem_ball_zero_iff.mpr (by linarith))).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hdL.mono ?_) ?_ (by positivity)
    · exact fun x hx↦mem_ball_zero_iff.mpr (by linarith [hs hx])
    · intro x hx
      rw [mem_closedBall,dist_eq_norm]
      linarith [norm_sub_le (L x) (L w),hbL (hs hx),hbL (w:=w) (by linarith)]
  rw [← dist_eq_norm, ← dist_zero_right z]
  refine dist_le_div_mul_dist_of_mapsTo_ball
    (hd'.mono (ball_subset_ball (by linarith))) ?_ (mem_ball_zero_iff.mpr hz)
  intro w hw
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb' (mem_ball_zero_iff.mp hw)) (hb' (by simp;assumption)))
variable {K:Type*} [Field K] [NumberField K] [IsGalois ℚ K]
lemma Residual.xi_pitch {S:Finset (Spectrum K)} {g:ℂ→ℂ} (h:Residual S g)
    {s:ℂ} (hz:xi K s≠0) :
    logDeriv (xi K) s=(∑ w∈S,1/(s - w.z))+logDeriv g s:=by
  have hx (t):xi K t=((∏ w∈S,w.sheet t)*g t)*pole K:=by
    rw [← h.factor,normxi,div_mul_cancel₀ _ (pole_ne K)]
  have hg:Jet g (logDeriv g s) s:=by
    rw [logDeriv_apply]
    refine Jet.of_deriv (h.hd s).hasDerivAt (fun e↦hz ?_)
    rw [hx,e,mul_zero,zero_mul]
  have hs (w:Spectrum K):Jet w.sheet (1/(s - w.z)) s:=by
    have hn:s≠w.z:=fun e↦hz (e ▸ w.root)
    have he:1/(s - w.z)=(1 / -w.z)/w.sheet s:=by
      rw [Spectrum.sheet,div_div_div_cancel_right₀ (neg_ne_zero.mpr w.ne)]
    rw [he]
    exact Jet.of_deriv (w.sheet_diff _) (w.sheet_nz hn)
  have hp (T:Finset (Spectrum K)):Jet (fun t ↦ ∏ w∈T,w.sheet t)
      (∑ w∈T,1/(s - w.z)) s:=by
    induction T using Finset.induction_on with
    | empty=>simp;exact Jet.const _ one_ne_zero
    | @insert w T hw ih =>
      simp only [Finset.sum_insert hw,Finset.prod_insert hw]
      exact (hs w).mul ih
  have hj:=((hp S).mul hg).mul (Jet.const _ (pole_ne K))
  rw [add_zero] at hj
  exact (hj.congr (Eventually.of_forall hx)).logDeriv_eq
lemma summable_geo {r:ℝ} (hr:0≤r) (hlt:r<1) :
    Summable (fun n:ℕ↦(n+1:ℝ)*r^n):=by
  have h : ‖r‖ < 1:=by simpa [Real.norm_of_nonneg hr] using hlt
  simpa [add_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_lt_one hr hlt)
private lemma residual_diff {g:ℕ→ℂ→ℂ}
    (hg:∀ j,Residual (packet K j) (g j)) (s:ℂ) :
    Tendsto (fun j↦logDeriv (g j) s - logDeriv (g j) 0) atTop (𝓝 0):=by
  obtain ⟨C,hC,h⟩:=peel_bound K
  refine squeeze_zero_norm' ?_
    ((summable_geo (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (128*C*‖s‖)).tendsto_atTop_zero
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually
    (eventually_gt_atTop (4*‖s‖))] with j hj
  have hb:=(h _ _ _ (fun _ hw↦mem_packet.mp hw) (hg j)).2
  refine (slope (by positivity) (by nlinarith [one_le_bill j])
    (hg j).zero (hg j).hd
    (fun z hz↦(hg j).nz _ (mem_ball_zero_iff.mp hz).le)
    (fun z hz↦hb _ (mem_ball_zero_iff.mp hz).le) (by linarith)).trans (le_of_eq ?_)
  rw [bill,inv_pow]
  field_simp
  ring
def Spectrum.fraction (w:Spectrum K) (s:ℂ) :=
  (1/(s-w.z) - 1/(1-s-w.z))/2
variable (K)
lemma pitch_symm (s:ℂ):logDeriv (xi K) (1-s) = -logDeriv (xi K) s:=by
  have h:=(xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def,xi_symm] at h
  rw [logDeriv_apply,logDeriv_apply,h.deriv,xi_symm]
  ring
lemma partial_limit {s:ℂ} (hs:1<s.re) :
    Tendsto (fun j ↦ ∑ w∈packet K j,w.fraction s) atTop (𝓝 (formGrad K s)):=by
  choose g hg using fun j↦peel (packet K j)
  have h:=(tendsto_const_nhds (x:=formGrad K s)).sub
    (((residual_diff hg s).sub (residual_diff hg (1-s))).div_const 2)
  rw [sub_zero,zero_div,sub_zero] at h
  refine h.congr fun j ↦ ?_
  have jet:=xi_jet K hs
  simp only [Spectrum.fraction, ← Finset.sum_div,Finset.sum_sub_distrib,sub_sub_sub_cancel_right]
  rw [eq_sub_of_add_eq ((hg j).xi_pitch jet.nz).symm,
    eq_sub_of_add_eq ((hg j).xi_pitch ((xi_symm K _).trans_ne jet.nz)).symm,pitch_symm,jet.logDeriv_eq]
  ring
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Set Complex Moments Filter DirSeries
variable {K:Type*} [Field K] [NumberField K]
def Spectrum.signal (w:Spectrum K) (x:ℝ) :=
  ((((x:ℂ)^w.z+(x:ℂ)^(1-w.z)) - 1) - x)/(2*w.z*(1-w.z))
def waves (K:Type*) [Field K] [NumberField K] (x:ℝ) :=
  ∑' w:Spectrum K,w.signal x
lemma cpow_le {z:ℂ} (hz:0<z.re) {x:ℝ} (hx:x∈Moments.I) :
    ‖(x:ℂ)^z‖ ≤ 1:=by
  rcases hx.1.eq_or_lt with e | hp
  · have hn:z≠0:=by intro he;simp [he] at hz
    rw [← e,ofReal_zero,zero_cpow hn,norm_zero]
    exact zero_le_one
  rw [norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_le_one hx.1 hx.2 hz.le
variable [IsGalois ℚ K]
namespace Spectrum
variable (w:Spectrum K)
lemma strip':0<(1-w.z).re:=by rw [sub_re,one_re];exact sub_pos.mpr w.strip.2
lemma norm_signal {x:ℝ} (hx:x∈Moments.I) : ‖w.signal x‖ ≤ 2*w.mass:=by
  rw [signal,mass,norm_div,norm_mul,norm_mul,norm_ofNat,mul_assoc,div_mul_eq_div_div_swap,
    ← mul_div_assoc]
  have hp:=norm_pos_iff.mpr w.ne
  have hq:=norm_pos_iff.mpr w.one_sub_ne
  have hj:=norm_sub_le (((x:ℂ)^w.z+(x:ℂ)^(1-w.z))-1) (x:ℂ)
  rw [norm_real,Real.norm_of_nonneg hx.1] at hj
  have hk:=norm_sub_le ((x:ℂ)^w.z+(x:ℂ)^(1-w.z)) 1
  rw [norm_one] at hk
  (field_simp;linarith [cpow_le w.strip.1 hx,cpow_le w.strip' hx,hx.2,norm_add_le ((x:ℂ)^w.z) ((x:ℂ)^(1-w.z))])
lemma signal_moment (n:ℕ) :
    Moment n w.signal (-w.fraction (n+2)):=by
  have u:=(unit n).cast
  have v:=(linear n).cast
  push_cast at u v
  refine (((((Moments.cpow n w.strip.1).add (Moments.cpow n w.strip')).sub u).sub v).div _).reval ?_
  rw [fraction,show (n:ℂ)+w.z+1 = -(1-(n+2)-w.z) by ring,
    show (n:ℂ)+(1-w.z)+1=n+2-w.z by ring]
  have ha:1 - ((n:ℂ)+2) - w.z≠0:=by
    intro e;apply_fun Complex.re at e;simp at e;linarith [w.strip.1]
  have hb:(n:ℂ)+2-w.z≠0:=by
    intro e;apply_fun Complex.re at e;simp at e;linarith [w.strip.2]
  field_simp [w.ne,w.one_sub_ne]
  ring
end Spectrum
variable (K)
lemma waves_sum {x:ℝ} (hx:x∈Moments.I) :
    HasSum (fun w:Spectrum K↦w.signal x) (waves K x) :=
  ((summable_mass K).mul_left 2 |>.of_norm_bounded (fun w↦w.norm_signal hx)).hasSum
lemma wave_moment (n:ℕ):Moment n (waves K) (-formGrad K (n+2)):=by
  have:=countable_spectrum K
  have hm:=Moment.tsum_both (fun w:Spectrum K↦w.signal_moment n)
    ((summable_mass K).mul_left 2) (by
      intro w x hx
      rw [RCLike.ofReal_eq_complex_ofReal,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        (w.norm_signal hx))
  refine hm.1.reval (tendsto_nhds_unique (hm.2.hasSum.comp (packet_top K)) ?_)
  simp only [Function.comp_def,Finset.sum_neg_distrib]
  exact (partial_limit K (by simp;linarith)).neg
def ramps (x:ℝ) := ∑' q:PP,von K q*max (Real.exp (-q.y)-x) 0
omit [NumberField K] [IsGalois ℚ K] in
lemma ramps_cut (x t:ℝ) (hx:Real.exp (-t)≤x) :
    ramps K x = ∑ q∈through t,von K q*max (Real.exp (-q.y)-x) 0:=by
  refine tsum_eq_sum (fun q hq ↦ ?_)
  rw [mem_through,not_le] at hq
  rw [max_eq_right (sub_nonpos.mpr ((Real.exp_le_exp.mpr (neg_le_neg hq.le)).trans hx)),
    mul_zero]
private lemma bound {x c:ℝ} (hx:x∈Moments.I) (hc:0≤c)
    (n:ℕ) (hn:0<n) (m:ℝ) (hm:0 ≤ m) :
    ‖x^n*(m*max (c-x) 0)‖ ≤ m*c^2:=by
  by_cases h:x≤c
  · have hp:x^n≤x:=by
      cases n with
      | zero=>cases hn
      | succ n=>rw [pow_succ];exact mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)
    rw [max_eq_left (sub_nonneg.mpr h),mul_left_comm,
      Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr h)))]
    apply mul_le_mul_of_nonneg_left _ hm
    nlinarith [hx.1]
  rw [max_eq_right (by linarith)]
  (rw [mul_zero,mul_zero,norm_zero];positivity)
lemma ramps_moment (n:ℕ) (hn:0<n) :
    Moment n (fun x↦(ramps K x:ℂ)) (pitch K (n+2)):=by
  have hc (q:PP):Real.exp (-q.y)∈Moments.I :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.y_pos.le)⟩
  have hm:=Moment.tsum_both
    (fun q↦(ramp n (hc q)).smul (von K q)) (abs_von K (σ:=2) (by norm_num))
    (fun q x hx↦by
      rw [norm_real,Real.norm_of_nonneg (von_nonneg K q),
        show -2*q.y=(2:ℕ)* -q.y by norm_num,Real.exp_nat_mul]
      exact bound hx (hc q).1 n hn _ (von_nonneg K q))
  refine hm.1.cast.reval ?_
  rw [pitch,total,Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [term, ← Real.exp_nat_mul]
  push_cast
  ring_nf
def offsetTerm:=d K/2*Real.eulerMascheroniConstant - C K
lemma explicit {x:ℝ} (hx:x∈Ioc 0 1) :
    waves K x=(( (1-x)*Real.log x+offsetTerm K*(1-x) +
      d K/2*arch (k K) x+ramps K x:ℝ):ℂ):=by
  refine moment_unique (g:=fun x↦(( (1-x)*Real.log x+offsetTerm K*(1-x) +
    d K/2*arch (k K) x+ramps K x:ℝ):ℂ)) ?_ hx
  intro j
  let n:=2*j+2
  have hn:0<n:=by omega
  refine ⟨_,wave_moment K n, ?_⟩
  obtain ⟨m,hm⟩:k K ∣ n+2:=by rcases k_cases K with h|h <;> rw [h] <;> omega
  have h:=((((poleTerm n hn).add ((line n).smul (offsetTerm K))).cast.add
    ((arch_moment (k K) n m (by rcases k_cases K with h|h <;> omega) hm).smul
      ((d K:ℂ)/2))).add (ramps_moment K n hn))
  change Moment n _ _
  push_cast at h ⊢
  refine h.reval ?_
  rw [offsetTerm,formGrad]
  push_cast
  ring
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Set Filter
variable {K:Type*} [Field K] [NumberField K]
def RH (K:Type*) [Field K] [NumberField K]:=∀ w:Spectrum K,w.z.re=1/2
variable [IsGalois ℚ K]
lemma waves_cont:ContinuousOn (waves K) Moments.I:=by
  refine continuousOn_tsum ?_ ((summable_mass K).mul_left 2) (fun w _ hx↦w.norm_signal hx)
  intro w
  exact ((((Complex.continuous_ofReal_cpow_const w.strip.1).add
    (Complex.continuous_ofReal_cpow_const w.strip')).sub continuous_const |>.sub
    Complex.continuous_ofReal).div_const _).continuousOn
open Complex in
lemma phase_eq (z:ℂ) (t:ℝ) :
    (Real.exp t:ℂ)^z=exp (t*z):=by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le,Real.log_exp]
open Real
lemma phase_mod {z:ℂ} (hp:0≤z.re) (hq:z.re≤1)
    (u:ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp (u*z) - 1‖ ≤ 4*min 1 (|u| * ‖z‖):=by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  set v:=(u:ℂ)*z
  rcases le_total ‖v‖ 1 with h | h
  · rw [min_eq_right h]
    linarith [Complex.norm_exp_sub_one_le h,norm_nonneg v]
  · rw [min_eq_left h]
    apply (norm_sub_le ..).trans
    rw [Complex.norm_exp,norm_one]
    have hv:v.re≤1:=by simp [v];(simp only [abs_le,abs_lt] at *; nlinarith )
    linarith [exp_le_exp.mpr hv,exp_one_lt_d9]
lemma phase_sub (z:ℂ) (hp:0≤z.re) (hq:z.re≤1)
    (t u:ℝ) (hu : |u| ≤ 1) :
    ‖(exp (t+u):ℂ)^z - (exp t:ℂ)^z‖ ≤ exp (t*z.re)*(4*min 1 (|u| * ‖z‖)):=by
  rw [phase_eq,phase_eq,Complex.ofReal_add,add_mul,Complex.exp_add,
    ← mul_sub_one]
  rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (phase_mod hp hq u hu) (exp_pos _).le
lemma signal_sub (rh:RH K) (w:Spectrum K) {t u:ℝ} (ht:t≤0) (hu : |u| ≤ 1) :
    ‖w.signal (exp (t+u)) - w.signal (exp t)‖ ≤
      6*exp (t/2)*(w.mass*min 1 (|u| * w.h)):=by
  let r:=min 1 (|u| * w.h)
  have he (z:ℂ) (hp:1/2≤z.re) (hq:z.re≤1) (hz : ‖z‖ ≤ w.h) :
      ‖(exp (t+u):ℂ)^z - (exp t:ℂ)^z‖ ≤ exp (t/2)*(4*r):=by
    refine (phase_sub z (by positivity) hq t u hu).trans ?_
    unfold r
    gcongr
    nlinarith
  have h₁:=he w.z (rh w).ge w.strip.2.le (by (simp only [Spectrum.h] at *; linarith ))
  have h₂:=he (1-w.z) (by rw [Complex.sub_re,Complex.one_re,rh w];norm_num)
    (by rw [Complex.sub_re,Complex.one_re,rh w];norm_num)
    (by simpa [Spectrum.h] using norm_sub_le 1 w.z)
  have h₃:=he 1 (by norm_num) (by norm_num) (by simpa using w.h_one)
  simp only [Complex.cpow_one] at h₃
  rw [Spectrum.signal,Spectrum.signal, ← sub_div,norm_div,
    sub_sub_sub_comm,sub_sub_sub_cancel_right,add_sub_add_comm,
    norm_mul,norm_mul,Complex.norm_ofNat]
  have hp:=norm_pos_iff.mpr w.ne
  have hq:=norm_pos_iff.mpr w.one_sub_ne
  refine (div_le_div_of_nonneg_right (le_trans (norm_sub_le ..)
    (add_le_add (le_trans (norm_add_le ..) (add_le_add h₁ h₂)) h₃)) (by positivity)).trans ?_
  apply le_of_eq
  unfold r Spectrum.mass
  field_simp
  ring
lemma waves_sub (rh:RH K) :
    ∃ C:ℝ,0<C ∧ ∀ (t u:ℝ),1≤t → |u| ≤ exp (-t/2) →
      ‖waves K (exp (-t+u)) - waves K (exp (-t))‖ ≤ C*exp (-t)*(1+t)^2:=by
  obtain ⟨D,hD,h⟩:=weighted_mass K
  refine ⟨6*exp 1*D,by positivity,fun t u ht hu ↦ ?_⟩
  let a:=1/(1+t)
  have ha:0<a:=by positivity
  have ha':a≤1:=by bound
  let r:=exp (-t/2)
  have hr:0<r:=exp_pos _
  have hr' : |u| ≤ 1:=hu.trans (exp_le_one_iff.mpr (by linarith))
  have hx (x:ℝ) (hp:0<x) :
      min 1 (|u| * x)≤r*exp 1*x^(1-a):=by
    calc
      _ ≤ min 1 (r*x):=by gcongr
      _≤(r*x)^(1-a):=by
        rcases le_total 1 (r*x) with hl | hl
        · exact le_trans (min_le_left ..) (one_le_rpow hl (by positivity))
        · exact le_trans (min_le_right ..) (self_le_rpow_of_le_one (by positivity) hl
            (by linarith))
      _≤_:=by
        rw [mul_rpow hr.le hp.le]
        gcongr
        unfold r
        rw [← exp_add, ← exp_mul,exp_le_exp]
        grind
  have hsum {v:ℝ} (hv:v≤0):=waves_sum K ⟨(exp_pos v).le,exp_le_one_iff.mpr hv⟩
  refine le_of_tendsto ((hsum (v := -t+u) (by grind)).sub (hsum (v := -t) (by linarith))).norm ?_
  filter_upwards with S
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ w∈S,(6*r*(r*exp 1))*(w.mass*w.h^(1-a)):=by
      refine Finset.sum_le_sum fun w _↦(signal_sub rh w (by linarith) hr').trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx _ w.h_pos) w.mass_pos.le)
        (by positivity)).trans (le_of_eq (by unfold r;ring))
    _≤_:=by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (h a ha ha' S) (by positivity)).trans (le_of_eq ?_)
      rw [show exp (-t)=r*r by unfold r;rw [← exp_add,add_halves]]
      simp only [a,div_pow,one_pow,div_one,div_div_eq_mul_div]
      ring
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {X Z:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
open Hom
private lemma lz {n:Hy ℕ}:Legal (fun t:HFin n=>zval t) :=
  fun _=>plot_fun fun P _ _ ht=>Lift.plot_map (fun x:ℕ=>(x:ℤ)) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) ht))
lemma legal_phaseShift:Legal (phaseShift c):=by
  unfold phaseShift
  refine fun _=>plot_fun fun _ _ _ ha=>plot_fun fun _ r _ hb=>plot_fun fun P t _ hi => ?_
  exact Lift.plot_map₂ (· + ·)
    (Lift.plot_map₂ (· * ·) (Plot.app (lz P) ((ha.reindex r).reindex t)) (Lift.plot_map (fun x:ℕ=>(x:ℤ)) hi))
    (Lift.plot_map₂ (· * ·) (Plot.app (lz P) (hb.reindex t)) (Lift.plot_map (fun x:ℤ=>x^2) (Lift.plot_map (fun x:ℕ=>(x:ℤ)) hi)))
lemma legal_echo (v:Beat c Z):Legal (echo (X:=X) (I:=I) v):=by
  unfold echo;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum w13) (legal_auto I w13)) (plot_proof _)) (legal_auto X w13)) (legal_auto Z w13)) (plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w17) (legal_auto X w17)) (legal_auto Z w17)) (legal_auto Z w17)) (Plot.app (Beat.legal_w v w17) (Plot.app (Plot.app (Plot.app (legal_phaseShift w17) ((w12.reindex w14).reindex w18)) (w16.reindex w18)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w17) (legal_auto I w17)) (legal_auto _ w17)) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) w20)))) (Plot.app (((w8.reindex w10).reindex w14).reindex w18) w20))))))))))))))
namespace Beat
lemma w_neg_comp (v:Beat c Z) (a:(fixed ℤ)) :
    (v.w (-a)).comp (v.w a)=Hom.id Z:=by
  rw [← v.add,neg_add_cancel,v.zero]
@[simp] theorem dim_image (v:Beat c Z) (a:(fixed ℤ)) (U:Z.Sub) :
    ((v.w a).image U).dim=U.dim:=by
  refine le_antisymm (dim_image_le ..) ?_
  have h:=(v.w (-a)).dim_image_le ((v.w a).image U)
  rwa [← image_comp,w_neg_comp,show (Hom.id Z).image U=U by apply Sub.ext;intro x;simp [mem_image]] at h
lemma Locks.post {u:Beat c X} {v:Beat c Z} {f:HX.Hom X Z} (h:u.Locks v f) (a:(fixed ℤ)) :
    u.Locks v ((v.w a).comp f):=by
  intro b
  rw [Hom.comp_assoc,h,←Hom.comp_assoc,←Hom.comp_assoc (v.w b),←v.add,←v.add,
    show a+b=b+a by ring]
end Beat
namespace Sync
open Convolution
def nd (i j:ℕ):=i-j+(j-i)
def lag (i j:(fixed ℕ)):(fixed ℕ) :=
  (Prog.read ((_:(_:PUnit.{1})×ℕ)×ℕ) (fun ρ=>ℕ) (fun ρ=>nd ρ.1.2 ρ.2^2) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (i)) (j)) _ (zc (fun w0=>(zx (i) (zs (ℕ)) (fun w1 w2=>(zx (j) (zs (ℕ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℕ)))))))))))
private lemma lag_rep {i j:Hy ℕ} {p:NSA.ShelfModel.Stage} {x y:Sample→ℕ}
    (a:Rep p i x) (b:Rep p j y):Rep p (lag i j) (fun r=>nd (x r) (y r)^2):=by
  unfold lag
  exact zr (zm (zm zk a) b)
private lemma lag_sq (i j:Hy ℕ):(lag i j:Hy ℤ)=((i:Hy ℤ) - j)^2:=by
  refine zc fun _=>zx i (zs ℕ) fun x a=>zx j (zs ℕ) fun y b =>
    zb (zf (ze (phnat (α:=ℤ) (lag_rep a b)) (pnp 2 (ps (phnat (α:=ℤ) a) (phnat (α:=ℤ) b)))) ?_)
  intro r
  rw [Nat.cast_pow]
  rcases le_total (x r) (y r) with h|h
  · have e:(nd (x r) (y r):ℤ)=(y r:ℤ) - x r:=by unfold nd;omega
    rw [e];ring
  have e:(nd (x r) (y r):ℤ)=(x r:ℤ) - y r:=by unfold nd;omega
  rw [e]
def A (c:Clock G) (j:(fixed ℕ)) (z:c.Time) :=
  jump c.N (-2*j*zval z)
def B (c:Clock G) (z:c.Time) :=
  jump c.N (zval z)
lemma legal_A:Legal (A c):=by
  unfold A
  exact fun _=>plot_fun fun _ _ _ hj=>plot_fun fun P t _ hz =>
    Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P)
      (Lift.plot_map₂ (· * ·) (Lift.plot_map₂ (· * ·) (legal_auto _ P) (Lift.plot_map (fun x:ℕ=>(x:ℤ)) (hj.reindex t))) (Plot.app (lz P) hz)))
lemma legal_B:Legal (B c):=by
  unfold B
  exact fun _=>plot_fun fun P _ _ hz =>
    Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) (Plot.app (lz P) hz))
private lemma key (a b z:c.Time) (i j:(fixed ℕ)) :
    ∃ k:(fixed ℤ),
      zval z*(j:(fixed ℤ))^2+phaseShift c (A c j z a) (B c z b) i =
      zval z*lag i j+phaseShift c a b i+c.N*k:=by
  obtain ⟨l,L⟩:=zval_jump a (-2*j*zval z)
  obtain ⟨m,M⟩:=zval_jump b (zval z)
  use l*i+m*(i:(fixed ℤ))^2
  change zval z*(j:Hy ℤ)^2+(zval (jump c.N (-2*j*zval z) a)*i+zval (jump c.N (zval z) b)*(i:Hy ℤ)^2) =
    zval z*lag i j+(zval a*i+zval b*(i:Hy ℤ)^2)+c.N*(l*i+m*(i:Hy ℤ)^2)
  rw [L,M,lag_sq];ring
private lemma lag_le {i j:(fixed ℕ)} (hi:(Grow ((c.q:(fixed ℝ))) ((i:(fixed ℝ))) 1))
    (hj:(Grow ((c.q:(fixed ℝ))) ((j:(fixed ℝ))) 1)):lag i j≤c.M^2:=by
  have h:=c.M_trigger.2.shrink (Grow.of_not_flip c.S_trigger.2)
  have si:=(hnatCast_le (α:=ℝ)).mp (h.lt_of_mod hi (trop_hnatCast _)).le
  have sj:=(hnatCast_le (α:=ℝ)).mp (h.lt_of_mod hj (trop_hnatCast _)).le
  (suffices q7:∀ {i:ℕ} (capture:ℕ),i≤capture → ∀ {j:ℕ},j≤capture→nd i j^2≤capture^2 by exact (zc (fun w0=>(zx (i) (zs (ℕ)) (fun w1 w2=>(zx (c.M) (zs (ℕ)) (fun w3 w4=>(zp (si) (ple w2 w4) (fun w5 w6=>(zx (j) (zs (ℕ)) (fun w7 w8=>(zp (sj) (ple w8 (w4.reidx w5)) (fun w9 w10=>(zb (zf (ple (lag_rep ((w2.reidx w5).reidx w9) (w8.reidx w9)) (pnp 2 ((w4.reidx w5).reidx w9))) (fun w11=>(@q7 ((fun i=>w1 (w5.run i)) (w9.run w11)) ((fun i=>w3 (w5.run i)) (w9.run w11)) (w6 (w9.run w11)) (w7 (w9.run w11)) (w10 w11))))))))))))))))));intro i capture si j sj
  gcongr
  unfold nd;omega
lemma along (u:Beat c X) (v:Beat c Z) (num:(Arr I (fixed ℕ)))
    (f:I→(HX.Hom X Z)) (U:X.Sub)
    (nj:∀ i j,num i=num j→i=j)
    (nn:∀ i,(Grow ((c.q:(fixed ℝ))) ((num i:(fixed ℝ))) 1))
    (lf:Legal f) (hl:∀ i,u.Locks v (f i)) (hu:u.Stable U)
    (j:I) (a b:c.Time) :
    G.res c.T*((f j).image U).dim≤G.res c.N *
    ravg fun z=>((echo v num f (A c (num j) z a) (B c z b)).image U).dim:=by
  let d (i:I):=lag (num i) (num j)
  let g (i:I):=(v.w (phaseShift c a b (num i))).comp (f i)
  have good:Good c d g u v:={
    bound i:=lag_le (nn i) (nn j)
    lock i:=(hl i).post _
    ld:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w1) (Plot.app (legal_ieval_const num w1) w4)) (legal_auto _ w1))))))
    lf:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w1) (legal_auto X w1)) (legal_auto Z w1)) (legal_auto Z w1)) (Plot.app (Beat.legal_w v w1) (Plot.app (Plot.app (Plot.app (legal_phaseShift w1) (legal_auto a w1)) (legal_auto b w1)) (Plot.app (legal_ieval_const num w1) w4)))) (Plot.app (lf w1) w4))))) }
  have hz:d j=0:=by
    unfold d
    refine zc fun _=>zx (num j) (zs ℕ) fun x a=>zb (zf (ze (lag_rep a a) (zs (0:ℕ))) ?_)
    intro r
    simp [nd]
  have hd (i) (ne:i≠j):d i≠0:=by
    have e:num i≠num j:=fun h=>ne (nj i j h)
    unfold d
    refine zc fun _=>zx (num i) (zs ℕ) fun x a=>zx (num j) (zs ℕ) fun y b =>
      zp e (zn (ze a b)) fun q hq=>zb (zf (zn (ze (lag_rep (a.reidx q) (b.reidx q)) (zs (0:ℕ)))) ?_)
    intro r
    have:=hq r
    unfold nd
    exact pow_ne_zero _ (by omega)
  have k (z:c.Time) :
      tuned c v d g z =
      (v.w (zval z*(num j:(fixed ℤ))^2)).comp
        (echo v num f (A c (num j) z a) (B c z b)):=by
    unfold tuned g d echo
    have lt:Legal (fun i=>(v.w (phaseShift c (A c (num j) z a) (B c z b) (num i))).comp (f i)) :=
      fun _=>plot_fun fun P _ _ hi =>
        Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto Z P))
          (Plot.app (v.legal_w P) (Plot.app (Plot.app (Plot.app (legal_phaseShift P) (legal_auto _ P)) (legal_auto _ P))
            (Plot.app (legal_ieval_const num P) hi)))) (Plot.app (lf P) hi)
    rw [comp_sum _ lt]
    apply Hom.sum_congr;intro i
    obtain ⟨m,e⟩:=key a b z (num i) (num j)
    rw [← Hom.comp_assoc,← Hom.comp_assoc (v.w (zval z*(num j:(fixed ℤ))^2)),← v.add,← v.add,e,
      Beat.add_period]
  have h:=good.leading j hz hd U hu
  simp only [k,image_comp,Beat.dim_image] at h
  simpa only [g,image_comp,Beat.dim_image] using h
private lemma av {W:NSA.Obj.{0}} [Testable W] [Nonempty W] :
    Legal (fun f:W→G.R=>ravg f) :=
  fun P=>Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg P) (legal_auto W P)) (plot_proof (fun _=>(inferInstance:Testable W)))) (plot_proof _)) (plot_proof _)
private lemma evl {W:NSA.Obj.{0}}:Legal (fun e:HPerm W=>fun x:W=>e x) :=
  fun _=>plot_fun fun _ _ _ he=>plot_fun fun P r _ hx =>
    Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ P) (he.reindex r)) hx)
private lemma rotfun {W:NSA.Obj.{0}} [Testable W] [Nonempty W]
    {L R:W→HPerm W} {F:W→W→G.R}
    (l:Legal L) (r:Legal R) (f:Legal F) :
    Legal (fun a b z=>F (L z a) (R z b)) :=
  fun _=>plot_fun fun _ _ _ ha=>plot_fun fun _ u _ hb=>plot_fun fun P t _ hz =>
    Plot.app (Plot.app (f P) (Plot.app (Plot.app (evl P) (Plot.app (l P) hz)) ((ha.reindex u).reindex t)))
      (Plot.app (Plot.app (evl P) (Plot.app (r P) hz)) (hb.reindex t))
private lemma avdim {W:NSA.Obj.{0}} [Testable W] [Nonempty W]
    {F:W→G.R} (lf:Legal F) {a b:G.R} (h:∀ x,a≤b*F x):a≤b*ravg F:=by
  have lt:Legal (fun x=>b*F x):=fun _=>plot_fun fun P _ _ hx =>
    Plot.app (Plot.app (Scale.legal_mul P) (legal_auto b P)) (Plot.app (lf P) hx)
  have g:=ravg_mono (f:=fun _=>a) (fun _=>plot_fun fun P _ _ _=>legal_auto a P) lt h
  rwa [ravg_const,ravg_mul b lf] at g
private lemma rotate {W:NSA.Obj.{0}} [Testable W] [Nonempty W]
    (L R:W→HPerm W) (F:W→W→G.R)
    (l:Legal L) (r:Legal R) (f:Legal F) :
    ravg (fun a=>ravg (F a)) =
      ravg (fun a=>ravg (fun b=>ravg fun z=>F (L z a) (R z b))):=by
  symm
  calc
    _=ravg fun a=>ravg fun z=>ravg (F (L z a)):=by
      apply congrArg ravg;apply funext;intro a
      rw [ravg_swap _ ((rotfun l r f).app (legal_auto a))]
      apply congrArg ravg;apply funext;intro z
      exact ravg_equiv (R z) _ (f.app (legal_auto _))
    _=_:=by
      have lg:Legal (fun a z=>ravg (F (L z a))) :=
        fun _=>plot_fun fun _ _ _ ha=>plot_fun fun P t _ hz =>
          Plot.app (av P) (Plot.app (f P) (Plot.app (Plot.app (evl P) (Plot.app (l P) hz)) (ha.reindex t)))
      rw [ravg_swap _ lg]
      trans ravg (fun _:W=>ravg (fun a=>ravg (F a)))
      · apply congrArg ravg;apply funext;intro z
        exact ravg_equiv (L z) (fun a=>ravg (F a)) (fun _=>plot_fun fun P _ _ ha=>Plot.app (av P) (Plot.app (f P) ha))
      simp
end Sync
open Sync in
lemma synchrony (c:Clock G) (C:HX G kx):Synchrony c C:=by
  intro _ _ X Z I _ u v num f U nj nn lf hl hu small j
  have small':(Grow c.d (((f j).image U).dim) 1):=by
    exact (Grow.of_nonneg_le ((f j).image U).dim_nonneg ((f j).dim_image_le U)).trans small
  apply Clock.lost _ small'
  have ht:=Scale.Small.testable G c.Time
  let F:=fun a b=>((echo v num f a b).image U).dim
  have lecho:=((legal_echo v).app (legal_auto num)).app lf
  have lF:Legal F:=fun _=>plot_fun fun _ _ _ ha=>plot_fun fun P t _ hb =>
    Plot.app (Plot.app (Sub.legal_dim P) (legal_auto Z P)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto X P)) (legal_auto Z P))
      (Plot.app (Plot.app (lecho P) (ha.reindex t)) hb)) (legal_auto U P))
  have lA:=(legal_A (c:=c)).app (legal_auto (num j))
  have lB:=legal_B (c:=c)
  have lr:=rotfun lA lB lF
  rw [rotate _ _ F lA lB lF]
  refine avdim (fun _=>plot_fun fun P _ _ ha=>Plot.app (av P) (plot_fun fun Q r _ hb =>
    Plot.app (av Q) (Plot.app (Plot.app (lr Q) (ha.reindex r)) hb))) ?_
  intro a
  refine avdim (fun _=>plot_fun fun P _ _ hb=>Plot.app (av P) (Plot.app (Plot.app (lr P) (legal_auto a P)) hb)) ?_
  intro b
  exact along u v num f U nj nn lf hl hu j a b
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K:Amb} [NumberField K] {e:Pad p}
open Real
open scoped Classical
def table (p:Nat.Primes):𝓞 K →+* (FinEmb K p→cpInt p) :=
  RingHom.pi cpIntEmb
def cols (K:Amb) (p:Nat.Primes):Submodule (cpInt p) (FinEmb K p→cpInt p) :=
  Submodule.span _ (Set.range (table p))
omit [NumberField K] in
lemma table_mem (x:𝓞 K):table p x∈cols K p :=
  Submodule.subset_span ⟨x,rfl⟩
lemma cols_attain (v:FinEmb K p) (t:Finset (FinEmb K p)) :
    ∃ c∈cols K p,(∀ w∈t,c w=0) ∧ ‖(c v:Cp p)‖ = ∏ w∈t,sep v w:=by
  choose x hx using sep_attained v
  let c := ∏ w∈t,(table p (x w) - algebraMap _ _ (table p (x w) w))
  let A:=Algebra.adjoin (cpInt p) (Set.range (table (K:=K) p))
  have ha:A.toSubmodule=cols K p:=by
    rw [Algebra.adjoin_eq_span]
    rw [show Submonoid.closure (Set.range (table (K:=K) p))=_
          from Submonoid.closure_eq (table p).range.toSubmonoid]
    rfl
  refine ⟨c, ?_,fun w hw => ?_, ?_⟩
  · rw [← ha]
    change ∏ w∈t,_∈A
    exact prod_mem fun w _ =>
      A.sub_mem (Algebra.subset_adjoin ⟨_,rfl⟩) (A.algebraMap_mem _)
  · unfold c
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero hw (sub_self _)
  · unfold c
    rw [Finset.prod_apply]
    change ‖algebraMap (cpInt p) (Cp p) _‖ = _
    rw [map_prod,norm_prod]
    exact Finset.prod_congr rfl (fun w _=>hx w)
open Polynomial
variable {c:FinEmb K p→cpInt p}
lemma cols_expand (hc:c∈cols K p) {x:ℂ} (hx:Uniform K e x) :
    ∃ P:Polynomial (cpInt p), ∀ a,P.eval (hx.node a)=c (emb a):=by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩:=hy
    obtain ⟨P,hP⟩:=hx.expand_cp (le_loc (z:K).property)
      (finEmb_norm_le_one (padRes K e) z)
    exact ⟨P,fun a=>Subtype.ext (hP a)⟩
  | zero=>exact ⟨0,fun _=>eval_zero⟩
  | add y z _ _ hy hz =>
    obtain ⟨P,hP⟩:=hy
    obtain ⟨Q,hQ⟩:=hz
    exact ⟨P+Q,fun a=>by rw [eval_add,hP,hQ,Pi.add_apply]⟩
  | smul k y _ hy =>
    obtain ⟨P,hP⟩:=hy
    exact ⟨C k*P,fun a=>by rw [eval_mul,eval_C,hP,Pi.smul_apply,smul_eq_mul]⟩
private lemma root_dvd {R ι:Type*} [CommRing R] [IsDomain R] {f:ι→R}
    (hf:Function.Injective f) {s:Finset ι} {P:Polynomial R}
    (hz:∀ i∈s,P.eval (f i)=0) (y:R) :
    ∏ i∈s,(y - f i) ∣ P.eval y:=by
  have h : ∏ i∈s,(X - C (f i)) ∣ P:=by
    by_cases hp:P=0
    · rw [hp];exact dvd_zero _
    have hl:s.val.map f≤P.roots:=by
      rw [Multiset.le_iff_subset (s.nodup.map hf)]
      intro z hz'
      obtain ⟨i,hi,rfl⟩:=Multiset.mem_map.mp hz'
      exact (mem_roots hp).mpr (hz i hi)
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hp,Multiset.map_map] at hl
    exact hl
  have:(∏ i∈s,(X - C (f i))).eval y ∣ P.eval y:=eval_dvd h
  simpa [eval_prod] using this
lemma cols_le (hc:c∈cols K p) (v:FinEmb K p) {t:Finset (FinEmb K p)}
    (hz:∀ w∈t,c w=0) :
    ‖(c v:Cp p)‖ ≤ ∏ w∈t,sep v w:=by
  obtain ⟨e,rfl⟩:=padRes_surjective K p v
  obtain ⟨x,hx⟩:=exists_uniform K e
  obtain ⟨P,hP⟩:=cols_expand hc hx
  let s:=Finset.univ.filter fun a:Orbit K e=>emb a∈t
  have hd : ∏ a∈s,(hx.node 1 - hx.node a) ∣ c (padRes K e):=by
    rw [← emb_one, ← hP]
    apply root_dvd hx.node_injective
    intro a ha;rw [hP,hz _ (Finset.mem_filter.mp ha).2]
  refine (cp_le hd).trans_eq ?_
  have q : ∏ w∈s.image emb,sep (padRes K e) w = ∏ w∈t,sep (padRes K e) w:=by
    refine Finset.prod_subset (Finset.image_subset_iff.mpr (fun a ha =>
      (Finset.mem_filter.mp ha).2)) (fun w hw hn=>sep_one (fun h => ?_))
    obtain ⟨a,rfl⟩:=cluster_iff.mp h
    exact hn (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩)
  rw [← q,Finset.prod_image emb_injective.injOn, ← emb_one]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod,norm_prod]
  exact Finset.prod_congr rfl (fun a _=>(hx.sep _ a).symm)
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K:Amb} [NumberField K] {e:Pad p}
open Real
private lemma cp_dvd {x y:cpInt p} (h : ‖(y:Cp p)‖ ≤ ‖(x:Cp p)‖):x ∣ y:=by
  rcases (norm_nonneg (x:Cp p)).lt_or_eq with hx|hx
  · exact ⟨⟨(y:Cp p)/x,show ‖_‖ ≤ 1 by rw [norm_div];exact (div_le_one hx).mpr h⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hx)).symm⟩
  · have:y=0:=Subtype.ext (norm_le_zero_iff.mp (h.trans_eq hx.symm))
    rw [this];exact dvd_zero _
private lemma det_dvd {ι R:Type} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M N:Matrix ι ι R)
    (h:Submodule.span R (Set.range N.col)≤Submodule.span R (Set.range M.col)) :
    M.det ∣ N.det:=by
  rw [← Matrix.range_mulVecLin M] at h
  choose x hx using fun i=>LinearMap.mem_range.mp (h (Submodule.subset_span ⟨i,rfl⟩))
  let X:Matrix ι ι R := .of fun i j=>x j i
  have:M*X=N:=Matrix.ext fun i j=>congrFun (hx j) i
  rw [← this,Matrix.det_mul]
  exact dvd_mul_right _ _
private lemma triang {ι R:Type} [Finite ι] [LinearOrder ι] [CommRing R]
    (S:Submodule R (ι→R)) (b:ι→(ι→R)) (hb:∀ i,b i∈S)
    (ht:∀ i j,j < i→b i j=0)
    (hp:∀ x∈S, ∀ i,(∀ j,j < i→x j=0)→b i i ∣ x i) :
    Submodule.span R (Set.range b)=S:=by
  let M:=Submodule.span R (Set.range b)
  have step {x} (hn:x∉M):∃ i:ι,x i≠0 ∧ ∀ j,j < i→x j=0:=by
    have ne:x≠0:=fun hz=>hn (hz ▸ M.zero_mem)
    obtain ⟨i,hi,h⟩:=Set.exists_min_image {i | x i≠0} id (Set.toFinite _)
      (Function.ne_iff.mp ne)
    exact ⟨i,hi,fun j hj=>by_contra fun h'=>hj.not_ge (h _ h')⟩
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))
  intro x hx
  by_contra hn
  obtain ⟨i,⟨y,hy,hm,hyz⟩,hi⟩:=Set.exists_max_image
    {i | ∃ y∈S,y∉M ∧ ∀ j,j < i→y j=0} id (Set.toFinite _)
    (by obtain ⟨j,_,hj⟩:=step hn;exact ⟨j,x,hx,hn,hj⟩)
  obtain ⟨a,ha⟩:=hp y hy i hyz
  have hmn:y - a•b i∉M:=fun h=>hm (sub_add_cancel y (a•b i) ▸
    M.add_mem h (M.smul_mem a (Submodule.subset_span ⟨i,rfl⟩)))
  obtain ⟨j,hj,hjz⟩:=step hmn
  have hle:j ≤ i:=hi j ⟨_,S.sub_mem hy (S.smul_mem a (hb i)),hmn,hjz⟩
  apply hj
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rcases hle.lt_or_eq with hjl|rfl
  · rw [hyz j hjl,ht i j hjl,mul_zero,sub_self]
  · rw [ha,mul_comm,sub_self]
variable [LinearOrder (FinEmb K p)]
lemma det_norm (M:Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM:Submodule.span (cpInt p) (Set.range M.col)=cols K p) :
    ‖(M.det:Cp p)‖ = ∏ v:FinEmb K p, ∏ w with w<v,sep v w:=by
  let t (v:FinEmb K p):=Finset.univ.filter (· < v)
  choose b hb hz he using fun v=>cols_attain v (t v)
  let T:=Matrix.of fun i j=>b j i
  have low i j (h:j < i):b i j=0 :=
    hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hs:Submodule.span (cpInt p) (Set.range T.col)=cols K p :=
    triang _ b hb low (fun x hx i hi=>cp_dvd ((cols_le hx i
      (fun j hj=>hi _ (Finset.mem_filter.mp hj).2)).trans_eq (he i).symm))
  rw [← hM] at hs
  rw [le_antisymm (cp_le (det_dvd T M hs.ge)) (cp_le (det_dvd M T hs.le)),
    Matrix.det_of_isLowerTriangular T (fun i j h=>low j i h)]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod,norm_prod]
  exact Finset.prod_congr rfl fun i _=>he i
private lemma lower_sum {ι:Type} [Fintype ι] [LinearOrder ι] (f:ι→ι→ℝ)
    (hf:∀ i j,f i j=f j i) (hz:∀ i,f i i=0) :
    ∑ i, ∑ j,f i j=2 * ∑ i, ∑ j with j < i,f i j:=by
  simp_rw [two_mul,Finset.sum_filter]
  conv=>rhs;rhs;rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _ => ?_))
  rw [hf j i]
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
  · simp [hz]
  · rw [ite_eq_right h.not_gt,ite_eq_left h,zero_add]
lemma det_contacts (M:Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM:Submodule.span (cpInt p) (Set.range M.col)=cols K p) :
    -log (‖(M.det:Cp p)‖ ^ 2) = ∑ v:FinEmb K p,localDiffAt v:=by
  have ne (v w:FinEmb K p) (h:w∈Finset.univ.filter (· < v)):sep v w≠0 :=
    (sep_pos (Finset.mem_filter.mp h).2.ne').ne'
  simp only [localDiffAt,finsum_eq_sum_of_fintype]
  rw [lower_sum _ (fun i j=>by rw [contact_eq,contact_eq,sep_symm]) contact_self,
      det_norm M hM,log_pow,log_prod (fun v _=>Finset.prod_ne_zero_iff.mpr (ne v))]
  simp [contact_eq,log_prod (ne _)]
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open scoped BigOperators
namespace Param
variable (u:Param)
def cap:ℕ:=pow2Aux ((100*A)*u.t)
lemma cap_dyadic:u.cap=2^((100*A)*u.t):=(pow2Aux _).2
lemma cap_real:(u.cap:ℝ)=u.X^(100*A):=by
  rw [cap_dyadic,X,r_eq,Nat.cast_pow,Nat.cast_pow, ← pow_mul,Nat.mul_comm]
abbrev Index:=Option (Fin u.cap)
def dF:ℕ:=u.r^5
lemma dF_dyadic:u.dF=2^(u.t*5):=by rw [dF,r_eq, ← pow_mul]
instance:NeZero u.dF:=⟨by rw [dF];exact pow_ne_zero _ (NeZero.ne _)⟩
def lvl:u.Index→ℕ
  | none=>u.dF
  | some _=>u.D
instance (i:u.Index):NeZero (u.lvl i):=by cases i <;> unfold lvl <;> infer_instance
def allowance:u.Index→ℝ
  | none=>u.X^22
  | some _=>1/u.X^(50*B)
end Param
structure Arena (E:Geo) (u:Param) (K:Amb) [NumberField K] [IsGalois ℚ K] where
  p:Nat.Primes
  p_good:E.Good p
  p_large:u.P≤Real.log p.val
  p_small:Real.log p.val≤2*u.P
  unram:Unram K p
  imag:∃ i:K,i^2 = -1
  theta:K
  theta_unit:∀ q (v:FinEmb K q), ‖v theta‖ = 1
  theta_arch:∀ v:Arch K, ‖v theta‖ ≤ Real.exp 1
  exc:Finset Nat.Primes
  exc_good:∀ q∉exc,E.Good q
  exc_cost:(∑ q∈exc,diffLog K q)≤u.L^2
  grid_le:grid u.D≤Defined E K
  iso:u.Γ ≃+ Grid u.D
  b15:Pt
  b15_mem:b15∈Defined E K
  b15_order:addOrderOf b15=15
  action:Gal(K/ℚ)→(u.Γ ≃+ u.Γ)
  action_inertia:∀ q∉exc, ∀ (w:FinEmb K q) (σ τ:Gal(K/ℚ)),
    IsInertia w (σ*τ⁻¹)→action σ=action τ
namespace Arena
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
  (B:Arena E u K)
def h (σ:Gal(K/ℚ)):K:=σ⁻¹ B.theta
def Hot (q:Nat.Primes):Prop:=q∉B.exc ∧ ¬Unram K q
def Avoid (z:Pt):Prop :=
  ∀ (q:Nat.Primes),q=B.p∨B.Hot q →
    ∀ (e:ℂ ≃+* Cp q) (k:ℕ),E.delta (.fin e) ((2^k:ℕ)•z)=1
def Follows {q:Nat.Primes} (w:FinEmb K q) (τ:Gal(K/ℚ)) (z:Gal(K/ℚ)→Pt):Prop :=
  ∃ (e:ℂ ≃+* Cp q) (_:∀ x:K,e x=w (τ x))
    (L:Amb) (_:K≤L) (A:Pt) (_:A∈Defined E L) (g:Gal(K/ℚ)→AutC),
    Fixes (g τ) L ∧
    (∀ σ:Gal(K/ℚ),IsInertia w (σ*τ⁻¹)→z σ - z τ=E.auto (g σ) A - A) ∧
    ∀ x∈L, ‖e x‖ ≤ 1 →
      ∃ f:Polynomial ℂ,(∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ:Gal(K/ℚ),IsInertia w (σ*τ⁻¹)→f.eval (B.h σ:ℂ)=g σ x
open Classical in
def Light (z:u.Index→Gal(K/ℚ)→Pt):Prop :=
  ∀ s:Finset Nat.Primes,(∀ q∈s,B.Hot q) →
    (∑ q∈s,diffLog K q*𝔼 w:FinEmb K q,
        if ∃ i σ τ,IsInertia w (σ*τ⁻¹)∧z i σ≠z i τ then (1:ℝ) else 0)
      ≤ u.P^Param.A
end Arena
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
structure Switch (B:Arena E u K) (M:Type) where
  β:u.Index→M→ℤ
  β_bound:∀ i m, |β i m| ≤ u.r
  z:u.Index→Gal(K/ℚ)→Pt
  z_mem:∀ i σ,z i σ∈Defined E K
  z_height:∀ i σ,height E (z i σ)≤u.allowance i
  b:Pt
  b_mem:b∈Defined E K
  b_tors:IsOfFinAddOrder b
  avoid:B.Avoid b
  avoid_z:∀ i σ,B.Avoid (b+u.lvl i•z i σ)
  light:B.Light z
  follows:∀ (q:Nat.Primes),B.Hot q →
    ∀ (w:FinEmb K q) (τ:Gal(K/ℚ)) (i:u.Index),
      (∀ σ,IsInertia w (σ*τ⁻¹)→z i σ=z i τ) ∨
      B.Follows w τ (z i)
namespace Switch
variable {B:Arena E u K} {M:Type} (S:Switch B M)
def Hit (w:FinEmb K B.p) (σ:Gal(K/ℚ)) (t:u.Index→u.Γ):Prop :=
  ∃ e:ℂ ≃+* Cp B.p,(∀ x:K,e x=w (σ x)) ∧
    ∀ i,E.delta (.fin e) (S.z i σ - B.iso (t i))<1
def CanShift {T:Type*} (w:FinEmb K B.p) (σ:Gal(K/ℚ))
    (tag:M→T) (sh:M→u.Γ):Prop :=
  ∃ t,S.Hit w σ t ∧ ∃ χ:T→u.Γ, ∀ m,
    sh m=B.action σ (-(∑ i,S.β i m•t i))+χ (tag m)
end Switch
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Ctx)
section
variable {P:Setup K S} [Flow.Laws P.flow]
lemma Q_injective (x:Desk P α) (v) {d:ℝ} (hd:0≤d)
    {f:α→β} (inj:Function.Injective f) :
    x.ctx.Q v 0 (.exact d f)=d*x.e:=by
  change _=d*x.ctx.ent id
  rw [x.ctx.ent_inj Function.injective_id,Finset.mul_sum,
    x.ctx.Q_exact_inj v 0 (fun _=>hd) inj]
  simp
lemma quiet_of_sound [World.Rules S v.1] (x:Desk P α)
    (s:Sound x.ctx v 0 0 0 (x.world v)) (q:(x.world v).Quiet id) :
    x.e=0:=by
  have:=x.finite
  let:=Fintype.ofFinite α
  let n:=Fintype.card α
  let σ:α ≃ Fin n:=Fintype.equivFin α
  let f:α→ℤ:=fun i=>(σ i).val
  have inj:Function.Injective (fun i=>(f i:ZMod (v.1.val^n))):=by
    have val (i):(f i:ZMod (v.1.val^n)).val=(σ i).val:=by
      rw [show (f i:ZMod (v.1.val^n))=((σ i).val:ℕ) by simp [f]]
      exact ZMod.val_natCast_of_lt ((σ i).isLt.trans (Nat.lt_pow_self v.1.property.one_lt))
    intro i j e
    exact σ.injective (Fin.ext (by rw [← val, ← val];exact congrArg ZMod.val e))
  let F:=Classical.ofNonempty (α:=Frame S)
  let b:Band:=⟨1,v.1.val,one_pos,by exact_mod_cast v.1.property.one_lt⟩
  obtain ⟨d,hd,h⟩:=World.Rules.quiet_hit (fun i=>(f i:Ainf v.1))
    (bandLabel F b n) (q (fun i=>(f i:Ainf v.1)) n)
  have cost:=s.add_digit 0 d F b n f (one_mul _) hd.le (by rw [sub_zero];exact h)
  rw [add_zero,zero_add,Flow.Ctx.Q_zero,Q_injective x _ hd.le inj] at cost
  exact le_antisymm (nonpos_of_mul_nonpos_right cost hd) x.e_nonneg
end
open Kit
namespace Estate
variable [WAPI] {k:Kit C} (E:Estate k)
include E
lemma single (d:Desk k.setup α) (v:FinPlace K) :
    Sound d.ctx v 0 0 0 (d.world v):=by
  let:Flow.Laws k.setup.flow:=k.flow_laws
  let p:=(st d).reel.console
  have q:p.Prices (E.arena v) (d.ctx.Q (some v) 0):=by
    rw [funext (Q_single d (some v)),E.lab v]
    exact (st d).ready.console_prices (E.arena v)
  apply q.sound (c:=d.ctx) (p:=p) (st d).ready.console _ (E.forward d v)
  · exact fun _=>World.Carries.refl _ id
  · intro i
    exact (eventually_ge 0).mono fun _ hr=>(st d).ready.ported hr
  · have e:p.run (v:=v) 0=(st d).reel.bare:=funext p.run_zero
    rw [e]
    exact E.see d v
lemma sound (c:Ctx k.setup.flow) (v:FinPlace K) (s) (t) (h)
    (hh:∀ i,h ≤ s i) :
    ∃ w,Sound c v s t h w:=by
  let:Flow.Laws k.setup.flow:=k.flow_laws
  let x:=rig c s
  have run:=rig_run c s
  let p:=x.panel h
  have g:p.Valid:=run.panel h
  have q:p.Prices (E.arena v) (c.Q (some v) s):=by
    rw [funext (Q_eq c (some v) s),E.lab v]
    exact run.panel_prices (E.arena v) (rig_anchor c hh)
  obtain ⟨w,sw⟩:=Sees.exists_world (E.arena v)
    (p.run_light t (run.panel_light h)) (g.open t)
  have add:=Eventually.of_forall (f:=horizon) (x.panel_run_add h t)
  refine ⟨w,q.sound g sw (sw.forward (rig_behind c s) add) ?_ ?_⟩
  · intro i
    exact (E.see (c.desk i).2 v).sees sw add (rig_inlet c s i)
  · intro i
    filter_upwards [eventually_ge 0] with r hr
    exact (rig_start c s i hr).add
lemma probing:Probing k.setup where
  single:=E.single
  sound:=E.sound
  quiet d v :=
    letI:Flow.Laws k.setup.flow:=k.flow_laws
    quiet_of_sound d (E.single d v)
  cold:=cold_limit
  scale:=cold_scale
end Estate
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
