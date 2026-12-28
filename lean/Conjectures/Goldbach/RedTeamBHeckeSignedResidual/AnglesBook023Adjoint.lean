import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook022Rankin
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book023Adjoint, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Adjoint.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩
theorem squareIndicator_apply {n : ℕ} (hn : n ≠ 0) :
    squareIndicator n = if IsSquare n then 1 else 0 := by
  simp [squareIndicator, hn]
theorem square_of_coprime {m n : ℕ} (h : m.Coprime n) (hs : IsSquare (m*n)) :
    IsSquare m := by
  obtain ⟨k,hk⟩ := hs
  have hu : IsUnit (GCDMonoid.gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hu (show m*n = k^2 by rwa [sq])
  exact ⟨a, by rwa [← sq]⟩
theorem squareIndicator_mul : IsMultiplicative squareIndicator := by
  refine ⟨by simp [squareIndicator], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have he : IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
    exact ⟨fun hs => ⟨square_of_coprime h hs, square_of_coprime h.symm (mul_comm m n ▸ hs)⟩,
      fun ⟨ha,hb⟩ => ha.mul hb⟩
  simp only [squareIndicator_apply (mul_ne_zero hm hn), squareIndicator_apply hm,
    squareIndicator_apply hn, he]
  split_ifs <;> simp_all
theorem square_power {p k : ℕ} (hp : p.Prime) : IsSquare (p^k) ↔ Even k := by
  constructor
  · intro hs
    simpa only [Nat.factorization_pow_self hp] using
      (Nat.isSquare_iff_even_factorization.mp hs p hp)
  · rintro ⟨j, rfl⟩
    exact ⟨p^j, pow_add p j j⟩
theorem alternating (k : ℕ) :
    ∑ j ∈ range (k+1), (-1:ℤ)^j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.even_add_one]
    rcases Nat.even_or_odd k with h | h
    · simp [h, pow_succ, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]
theorem liouville_zeta : liouville * zeta = squareIndicator := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [squareIndicator, liouville_apply_one]
  | prime_pow p k hp _ =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
      alternating, square_power hp]
  | coprime a b _ _ hab ha hb =>
    rw [IsMultiplicative.map_mul_of_coprime _ hab, ha, hb,
      squareIndicator_mul.map_mul_of_coprime hab]
    exact isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
end GLPrime.Eisen.Adjoint
end
end

-- Adjoint.Basic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
def liu (n : ℕ) : ℂ := liouville n
def weights (n : ℕ) : ℂ := wt l g n
def A := LSeries.convolution (liu) (weights l g)
def mark (α : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (n : ℕ) := a n * α n
def chi (α : DirichletCharacter ℂ Q) (n : ℕ) := α n
lemma liu_norm (n : ℕ) : ‖liu n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [liu,hn]
  rw [liu,liouville_apply hn]
  simp
lemma mark_norm (f : ℕ → ℂ) (n : ℕ) : ‖mark α f n‖ ≤ ‖f n‖ := by
  rw [mark,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (α.norm_le_one _)
lemma mark_conv (f g : ℕ → ℂ) : mark α (LSeries.convolution (f) (g)) = LSeries.convolution (mark α f) (mark α g) := by
  funext n
  simp only [mark,LSeries.convolution_def,sum_mul]
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp h).1
  change i*j = n at he
  rw [← he,Nat.cast_mul,map_mul]
  ring
lemma liu_twist : LSeries.convolution (mark α liu) (chi α) =
    fun n => (squareIndicator n:ℂ) * α n := by
  funext n
  simp only [LSeries.convolution_def,← liouville_zeta,coe_mul_zeta_apply,Int.cast_sum,sum_mul]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => mark α liu i * chi α j)]
  refine sum_congr rfl fun i hi => ?_
  rw [mark,liu,chi,mul_assoc,← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)]
lemma mark_zero (l : ℕ) (g : ℕ → ℂ) : mark α (A l g) 0 = 0 := by
  rw [mark,A,LSeries.convolution_map_zero,zero_mul]
lemma liu_sum (hs : 1 < s.re) : LSeriesSummable (mark α liu) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  exact fun n _ => (mark_norm α _ n).trans (liu_norm n)
lemma A_sum (hg : Form N l ξ g) (hs : 1 < s.re) :
    LSeriesSummable (mark α (A l g)) s := by
  rw [A,mark_conv]
  exact (liu_sum α hs).convolution (Rankin.coef_sum α l g hg hs)
lemma A_plain_sum (hg : Form N l ξ g) (hs : 1 < s.re) :
    LSeriesSummable (A l g) s := by
  have he : mark (1 : DirichletCharacter ℂ 1) (A l g) = A l g := by
    funext n
    have hn : IsUnit (n:ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _)
    rw [mark,MulChar.one_apply hn,mul_one]
  rw [← he]
  exact A_sum _ _ _ hg hs
end GLPrime.Eisen.Adjoint
end
end

-- Adjoint.Dirichlet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Rankin (L2 rankinL)
variable [NeZero Q]
lemma sq_series (hs : 1 < s.re) :
    LSeries (fun n => (squareIndicator n:ℂ) * α n) s = L2 α s := by
  let f : ℕ → ℂ := fun n => (squareIndicator n:ℂ) * α n
  have hi : Function.Injective (fun n : ℕ => n^2) := fun _ _ he =>
    (pow_left_inj₀ (by omega) (by omega) (by decide : 2 ≠ 0)).mp he
  have hh : Function.support (LSeries.term f s) ⊆ Set.range (fun n : ℕ => n^2) := by
    intro n hn
    by_cases hz : n = 0
    · exact ⟨0,by simp [hz]⟩
    by_cases hp : IsSquare n
    · obtain ⟨m,rfl⟩ := hp
      exact ⟨m,sq m⟩
    exact (hn (by simp [f,LSeries.term_of_ne_zero hz,squareIndicator_apply hz,hp])).elim
  have ht : 1 < (2*s).re := by simp;linarith
  rw [LSeries,← hi.tsum_eq hh,L2,DirichletCharacter.LFunction_eq_LSeries _ ht,LSeries]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  have he : (↑(n^2:ℕ):ℂ)^s = (n:ℂ)^(2*s) := by
    rw [Nat.cast_pow,sq,two_mul,Complex.cpow_add _ _ (by exact_mod_cast hn)]
    simpa using Fold.num_cpow (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n) (n:ℂ) s
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hn),LSeries.term_of_ne_zero hn,he]
  simp only [f,squareIndicator_apply (pow_ne_zero _ hn),
    ite_eq_left (show IsSquare (n^2) from ⟨n,sq n⟩),Int.cast_one,one_mul,Nat.cast_pow,map_pow,
    MulChar.pow_apply' _ two_ne_zero]
lemma liu_L (hs : 1 < s.re) :
    LSeries (mark α liu) s * α.LFunction s = L2 α s := by
  rw [DirichletCharacter.LFunction_eq_LSeries α hs,
    ← LSeries_convolution' (liu_sum α hs) (α.LSeriesSummable_of_one_lt_re hs)]
  change LSeries (LSeries.convolution (mark α liu) (chi α)) s = _
  rw [liu_twist,sq_series α hs]
lemma rankin (hg : Form N l ξ g) (hs : 1 < s.re) :
    rankinL α l g s = α.LFunction s * LSeries (mark α (A l g)) s := by
  rw [rankinL,← liu_L α hs,A,mark_conv,
    LSeries_convolution' (liu_sum α hs) (show LSeriesSummable (mark α (weights l g)) s from
      Rankin.coef_sum α l g hg hs)]
  change _ = α.LFunction s * (LSeries (mark α liu) s * LSeries (Rankin.coefR α l g) s)
  ring
open Zag
theorem three_series [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q)
    (h₂ : N^2 ∣ Q)  (hα : α.IsPrimitive) (hn : α^2 ≠ 1) (hs : 1 < s.re) :
    three (ξ:=ξ) α l g h s = arch α l s * LSeries (mark α (A l g)) s := by
  have hp : 0 < s.re := by linarith
  have hq : (Q:ℂ)^(s/2) ≠ 0 := q_power _
  have hc := gamma_ne α hp
  apply mul_left_cancel₀ (ell_ne_right α hα hs.le)
  rw [← three_eq α l g hg h h₂ hα hn,
    Rankin.series_eq α l g hg h h₂ hα hs,rankin α l g hg hs,ell_eq α hp,arch]
  field_simp
end GLPrime.Eisen.Adjoint
end
end

-- Smooth.MellinKernel
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def bump (x t : ℝ) (z : ℂ) : ℂ := cexp (z^2/2 + (z+t*I)*x)
def packet (F : ℂ → ℂ) (x t : ℝ) (z : ℂ) := bump x t z * F (z+t*I)
def kernel (F : ℂ → ℂ) (x t : ℝ) := verticalInt (packet F x t) 0
theorem bump_diff (x t : ℝ) : Differentiable ℂ (bump x t) := by unfold bump; fun_prop
theorem bump_norm (x t : ℝ) (z : ℂ) :
    ‖bump x t z‖ = Real.exp (z.re^2/2+z.re*x) * gauss z.im := by
  rw [bump,norm_exp,gauss,← Real.exp_add]
  simp only [sq,add_re,mul_re,div_ofNat_re,I_re,ofReal_re,ofReal_im]
  congr 1
  ring
def PolyAt (F : ℂ → ℂ) (A : ℝ) (k : ℕ) (σ : ℝ) :=
  ∀ z : ℂ, z.re = σ → ‖F z‖ ≤ A*(1+|z.im|)^k
structure Strip (F : ℂ → ℂ) : Prop where
  diff : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → DifferentiableAt ℂ F z
  growth : ∃ A k, 0 ≤ A ∧ ∀ σ ∈ Icc (0:ℝ) 1, PolyAt F A k σ
variable {F : ℂ → ℂ} {A x t σ : ℝ} {k : ℕ}
theorem line_bound (ha : 0 ≤ A) (hb : PolyAt F A k σ) (x t : ℝ) {z : ℂ} (hz : z.re = σ) :
    ‖packet F x t z‖ ≤ Real.exp (σ^2/2+σ*x) * (A*(1+|t|)^k) * majorant k z.im := by
  have hh : 1 + |(z+t*I).im| ≤ (1+|t|)*(1+|z.im|) := by
    simp only [add_im,mul_im,ofReal_re,ofReal_im,I_im,I_re,zero_mul,add_zero,mul_one]
    nlinarith [abs_add_le z.im t,mul_nonneg (abs_nonneg t) (abs_nonneg z.im)]
  rw [packet,norm_mul,bump_norm,hz]
  apply (mul_le_mul_of_nonneg_left (hb (z+t*I) (by simp [hz]))
    (mul_nonneg (Real.exp_pos _).le (gauss_pos _).le)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh k) ha)
    (mul_nonneg (Real.exp_pos _).le (gauss_pos _).le)).trans
  rw [mul_pow,majorant]
  exact le_of_eq (by ring)
theorem Strip.packet_diff (h : Strip F) (x t : ℝ) {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℂ (packet F x t) z :=
  (bump_diff x t z).mul ((h.diff _ (by simpa)).comp z (differentiableAt_id.add_const _))
theorem Strip.shift (h : Strip F) (x t : ℝ) :
    kernel F x t = verticalInt (packet F x t) 1 := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  apply contour (C := Real.exp (1+|x|)*(A*(1+|t|)^k)) (k := k)
  · intro z hz
    exact h.packet_diff x t (by simpa using hz)
  intro z hz
  have hh : z.re ∈ Icc (0:ℝ) 1 := by simpa using hz
  apply (line_bound ha (hb _ hh) x t rfl).trans
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [hh.1,hh.2,mul_le_mul_of_nonneg_left (le_abs_self x) hh.1,abs_nonneg x]
theorem Strip.integrable (h : Strip F) (x t : ℝ) (hs : σ ∈ Icc (0:ℝ) 1) :
    Integrable (fun u => packet F x t (line σ u)) := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  have hc : Continuous (fun u => packet F x t (line σ u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (h.packet_diff x t (z := line σ u) (by simpa)).continuousAt.comp (line_cont σ).continuousAt
  apply ((majorant_int k).const_mul (Real.exp (σ^2/2+σ*x)*(A*(1+|t|)^k))).mono'
    hc.aestronglyMeasurable
  filter_upwards with u
  simpa only [line_im] using line_bound ha (hb _ hs) x t (line_re σ u)
def momentCost (k : ℕ) := ∫ u : ℝ, majorant k u
theorem momentCost_nn (k : ℕ) : 0 ≤ momentCost k := integral_nonneg (majorant_nonneg k)
theorem verticalInt_bound (ha : 0 ≤ A) (hb : PolyAt F A k σ) (x t : ℝ) :
    ‖verticalInt (packet F x t) σ‖ ≤
      Real.exp (σ^2/2+σ*x) * (A*(1+|t|)^k) * momentCost k := by
  rw [verticalInt,momentCost,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((majorant_int k).const_mul _)
  filter_upwards with u
  simpa only [line_im] using line_bound ha hb x t (line_re σ u)
end
end GLPrime.Smooth.Smoothed
end

-- Smooth.MellinSeries
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def raw (n : ℕ) : ℂ := cexp (-(Real.log n:ℂ)/2)
def sample (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) :=
  raw n * kernel F (x-Real.log n) t
def sumAt (F : ℂ → ℂ) (a : ℕ → ℂ) (x t : ℝ) :=
  ∑' n, a n * sample F x t n
theorem one_strip : Strip (fun _ => 1) := by
  refine ⟨fun _ _ => differentiableAt_const _,1,0,le_rfl.trans zero_le_one,?_⟩
  intro σ _ z _
  simp
theorem sample_one (x t : ℝ) (n : ℕ) :
    sample (fun _ => 1) x t n =
      raw n * (mass * gauss (x-Real.log n) * wave (x-Real.log n) t) := by
  let y := x-Real.log n
  rw [sample,kernel,verticalInt,← gauss_transform,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [packet,line,bump,wave,gauss,mul_one,ofReal_exp,ofReal_mul,ofReal_div,ofReal_zero,
    ofReal_neg,ofReal_one,ofReal_ofNat,ofReal_pow,← exp_add]
  congr 1
  ring_nf
  simp [I_sq]
  ring
variable {F : ℂ → ℂ} {a : ℕ → ℂ} {x t : ℝ}
def item (F : ℂ → ℂ) (a : ℕ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :=
  packet F x t (line 1 u) * LSeries.term a (1/2+(line 1 u+t*I)) n
theorem item_eq (ha : a 0 = 0) (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :
    item F a x t n u = (a n * raw n) * packet F (x-Real.log n) t (line 1 u) := by
  by_cases hn : n = 0
  · simp [item,hn,ha]
  have he : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hl : log (n:ℂ) = ↑(Real.log n) := by
    rw [← ofReal_natCast,ofReal_log (by positivity)]
  rw [item,LSeries.term_of_ne_zero hn,packet,packet,raw,bump,bump,
    cpow_def_of_ne_zero he,hl,div_eq_mul_inv (a n),← exp_neg,ofReal_sub]
  let z := line 1 u
  have hh : cexp (z^2/2+(z+t*I)*x) * cexp (-(↑(Real.log n)*(1/2+(z+t*I)))) =
      cexp (-(↑(Real.log n))/2) * cexp (z^2/2+(z+t*I)*(x-↑(Real.log n))) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  unfold z at hh
  linear_combination a n * F (line 1 u + t*I) * hh
theorem item_norm (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :
    ‖item F a x t n u‖ = ‖packet F x t (line 1 u)‖ * ‖LSeries.term a (3/2) n‖ := by
  rw [item,norm_mul]
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  rw [show (1/2+(line 1 u+t*I)).re = (3/2:ℂ).re by simp; norm_num]
theorem item_int (h : Strip F) (ha : a 0 = 0) (x t : ℝ) (n : ℕ) :
    Integrable (item F a x t n) := by
  rw [funext (item_eq ha F x t n)]
  exact (h.integrable _ _ (right_mem_Icc.mpr zero_le_one)).const_mul _
theorem item_summable (_h : Strip F) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    Summable (fun n => ∫ u : ℝ, ‖item F a x t n u‖) := by
  simp_rw [item_norm,integral_mul_const]
  exact hs.norm.mul_left _
theorem item_integral (h : Strip F) (ha : a 0 = 0) (x t : ℝ) (n : ℕ) :
    (∫ u : ℝ, item F a x t n u) = a n * sample F x t n := by
  simp_rw [item_eq ha,integral_const_mul,sample,h.shift,verticalInt,mul_assoc]
theorem sumAt_summable (h : Strip F) (ha : a 0 = 0) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    Summable (fun n => a n * sample F x t n) := by
  apply Summable.of_norm_bounded (item_summable h hs x t)
  intro n
  rw [← item_integral h ha]
  exact norm_integral_le_integral_norm _
theorem sumAt_eq (h : Strip F) (ha : a 0 = 0) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    sumAt F a x t = ∫ u : ℝ, packet F x t (line 1 u) * LSeries a (1/2+(line 1 u+t*I)) := by
  unfold sumAt
  simp_rw [← item_integral h ha x t]
  rw [integral_tsum_of_summable_integral_norm (item_int h ha x t) (item_summable h hs x t)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [item,LSeries,tsum_mul_left]
end
end GLPrime.Smooth.Smoothed
end

-- Smooth.ReflectedSeries
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def dual (F : ℂ → ℂ) (d : ℝ) (w : ℂ) (z : ℂ) :=
  w * cexp (d*z) * F z
structure Reflection (a b : ℕ → ℂ) (H : ℂ → ℂ) (d : ℝ) (w : ℂ) (L : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ L
  growth : ∃ A k, 0 ≤ A ∧ ∀ σ ∈ Icc (-1:ℝ) 1, PolyAt L A k σ
  right : ∀ z : ℂ, z.re = 1 → L z = LSeries a (1/2+z)
  left : ∀ z : ℂ, z.re = 1 → L (-z) = dual H d w z * LSeries b (1/2+z)
variable {a b : ℕ → ℂ} {H L : ℂ → ℂ} {d : ℝ} {w : ℂ}
theorem Reflection.cross (h : Reflection a b H d w L) (x t : ℝ) :
    verticalInt (packet L x t) (-1) = verticalInt (packet L x t) 1 := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  apply contour (C := Real.exp (1+|x|)*(A*(1+|t|)^k)) (k:=k)
  · exact fun z _ => ((bump_diff x t).mul (h.diff.comp (differentiable_id.add_const _))) z
  intro z hz
  have hh : z.re ∈ Icc (-1:ℝ) 1 := by simpa using hz
  apply (line_bound ha (hb _ hh) x t rfl).trans
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  have ht : z.re*x ≤ |x| := (le_abs_self (z.re*x)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hh))
  nlinarith [hh.1,hh.2]
theorem bump_swap (x t d : ℝ) (z : ℂ) :
    bump x t (-z) * cexp (d*(z+↑(-t)*I)) = bump (d-x) (-t) z := by
  rw [bump,bump,← exp_add,ofReal_sub,ofReal_neg]
  congr 1
  ring
theorem Reflection.mirror (h : Reflection a b H d w L) (x t u : ℝ) :
    packet L x t (line (-1) (-u)) =
      w * (packet H (d-x) (-t) (line 1 u) * LSeries b (1/2+(line 1 u+↑(-t)*I))) := by
  have he : line (-1) (-u) = -(line 1 u) := by simp [line,neg_add_rev,add_comm]
  have hn : -(line 1 u)+t*I = -(line 1 u + ↑(-t)*I) := by rw [ofReal_neg]; ring
  rw [he,packet,hn,h.left _ (by simp),dual,packet,← bump_swap]
  ring
theorem Reflection.summation (h : Reflection a b H d w L) (hk : Strip H)
    (ha : a 0 = 0) (hb : b 0 = 0) (hs : LSeriesSummable a (3/2))
    (ht : LSeriesSummable b (3/2)) (x t : ℝ) :
    sumAt (fun _ => 1) a x t = w * sumAt H b (d-x) (-t) := by
  have h₁ : sumAt (fun _ => 1) a x t = verticalInt (packet L x t) 1 := by
    rw [sumAt_eq one_strip ha hs,verticalInt]
    apply integral_congr_ae
    filter_upwards with u
    rw [packet,packet,h.right _ (by simp),mul_one]
  rw [h₁,← h.cross,verticalInt,← integral_neg_eq_self,
    sumAt_eq hk hb ht,← integral_const_mul]
  exact integral_congr_ae (.of_forall (h.mirror x t))
end
end GLPrime.Smooth.Smoothed
end

-- Smooth.VerticalMaximum
section
namespace GLPrime.Smooth.Edge
open Complex Filter Set Asymptotics
open scoped Topology
def FiniteGrowth (F : ℂ → ℂ) : Prop :=
  ∃ (B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ z : ℂ, ‖F z‖ ≤ Real.exp (B*(1+‖z‖)^k)
theorem slope_size {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) : 1 ≤ ‖z+2‖ :=
  le_trans (by rw [add_re,show (2:ℂ).re = 2 by norm_num]; linarith : 1 ≤ (z+2).re)
    (re_le_norm _)
theorem pl_growth {F : ℂ → ℂ} (h : FiniteGrowth F) (d : ℕ) :
    ∃ B : ℝ, (fun z => F z / (z+2)^d) =O[
        comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2))]
      fun z => Real.exp (B * Real.exp (1 * |z.im|)) := by
  obtain ⟨B,k,hB,h⟩ := h
  refine ⟨B*(4:ℝ)^k*k.factorial,IsBigO.of_bound 1 ?_⟩
  have hh : Tendsto (abs ∘ im) (comap (abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2))) atTop := tendsto_comap.mono_left inf_le_left
  have hu : ∀ᶠ z : ℂ in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2)),
      z ∈ re ⁻¹' Ioo (-(1/2:ℝ)) (3/2) :=
    (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
  filter_upwards [hh.eventually_ge_atTop 1,hu] with z hz hu
  change 1 ≤ |z.im| at hz
  change -(1/2:ℝ) < z.re ∧ z.re < 3/2 at hu
  rw [norm_div,norm_pow,one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  apply (div_le_self (norm_nonneg _) (one_le_pow₀ (slope_size hu.1.le))).trans
  apply (h z).trans
  rw [Real.exp_le_exp]
  have hr : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hn : 1+‖z‖ ≤ 4 * |z.im| := by linarith [norm_le_abs_re_add_abs_im z]
  have hpow := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp |z.im| (abs_nonneg _) k)
  calc
    _ ≤ B*(4* |z.im|)^k := by gcongr
    _ = B*4^k* |z.im|^k := by rw [mul_pow,mul_assoc]
    _ ≤ B*4^k*(Real.exp |z.im| * k.factorial) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring
theorem maximum {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : FiniteGrowth F) (d : ℕ)
    {A : ℝ} (h₁ : ∀ z : ℂ, z.re = -(1/2:ℝ) → ‖F z‖ ≤ A*‖z+2‖^d)
    (h₂ : ∀ z : ℂ, z.re = 3/2 → ‖F z‖ ≤ A*‖z+2‖^d)
    {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) (hz' : z.re ≤ 3/2) : ‖F z‖ ≤ A*‖z+2‖^d := by
  have hn (s : ℂ) (hs : -(1/2:ℝ) ≤ s.re) : 0 < ‖s+2‖ := lt_of_lt_of_le zero_lt_one (slope_size hs)
  rw [← div_le_iff₀ (pow_pos (hn z hz) d),← norm_pow,← norm_div]
  apply PhragmenLindelof.vertical_strip (a := -(1/2:ℝ)) (b := 3/2)
    (f := fun s => F s / (s+2)^d) _ _ _ _ hz hz'
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    have hs' : s ∈ re ⁻¹' Ici (-(1/2:ℝ)) :=
      closure_minimal (fun w (hw : w ∈ re ⁻¹' Ioo (-(1/2:ℝ)) (3/2)) => hw.1.le)
        (isClosed_Ici.preimage continuous_re) hs
    have hv := norm_pos_iff.mp (hn s hs')
    exact ((hd s).div ((differentiableAt_id.add_const (2:ℂ)).pow d)
      (pow_ne_zero _ hv)).differentiableWithinAt
  · exact ⟨1,by linarith [Real.pi_gt_three],pl_growth hg d⟩
  · intro s hs
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s hs.ge) d)]
    exact h₁ s hs
  intro s hs
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s (by linarith)) d)]
  exact h₂ s hs
end GLPrime.Smooth.Edge
end

-- Smooth.Archimedean
section
namespace GLPrime.Smooth.Edge
open Complex Finset
open scoped ComplexConjugate
noncomputable section
def factor {d : ℕ} (a : Fin d → ℕ) (s : ℂ) := ∏ i, Gammaℝ (s+a i/2)
variable {d : ℕ} (a : Fin d → ℕ) {s : ℂ}
theorem factor_ne (hs : 0 < s.re) : factor a s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply Gammaℝ_ne_zero_of_re_pos
  rw [add_re,div_ofNat_re,natCast_re]
  positivity
theorem gamma_ratio {z : ℂ} (hz : z ≠ 0) :
    ‖Gammaℝ (z+2)‖ ≤ ‖Gammaℝ z‖ * ‖z‖ := by
  rw [Gammaℝ_add_two hz,norm_div,norm_div,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
    (div_le_self (by positivity) (by norm_num))
theorem factor_conj (s : ℂ) : factor a (conj s) = conj (factor a s) := by
  simp only [factor,map_prod,← Gammaℝ_conj,map_add,map_div₀,map_natCast,map_ofNat]
end
end GLPrime.Smooth.Edge
end

-- Smooth.Completion
section
namespace GLPrime.Smooth.Edge
open Complex Finset Filter
open scoped ComplexConjugate
noncomputable section
theorem FiniteGrowth.mul {f g : ℂ → ℂ} (hf : FiniteGrowth f) (hg : FiniteGrowth g) :
    FiniteGrowth (fun s => f s * g s) := by
  obtain ⟨A,a,hA,ha⟩ := hf
  obtain ⟨B,b,hB,hb⟩ := hg
  refine ⟨A+B,a+b,by positivity,fun z => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  apply (mul_le_mul (ha z) (hb z) (norm_nonneg _) (Real.exp_pos _).le).trans
  have hh : 1 ≤ 1+‖z‖ := by simp
  gcongr <;> omega
theorem FiniteGrowth.prod {ι : Type} (S : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i, FiniteGrowth (g i)) : FiniteGrowth (fun s => ∏ i ∈ S, g i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,0,le_rfl,?_⟩
    simp
  | @insert i S hi ih =>
    simpa only [prod_insert hi] using (hg i).mul ih
theorem inv_gamma_growth (n : ℕ) :
    FiniteGrowth (fun s : ℂ => (Gammaℝ (s+n/2))⁻¹) := by
  refine ⟨4*(1+(n:ℝ))^2,2,by positivity,fun s => (Shim08.gammaR_estimate _).trans ?_⟩
  have hn := norm_add_le s ((n:ℂ)/2)
  rw [norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num] at hn
  have hb : 1+‖s+n/2‖ ≤ (1+(n:ℝ))*(1+‖s‖) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (norm_nonneg s)]
  rw [Real.exp_le_exp,mul_assoc,← mul_pow]
  gcongr
theorem inv_factor_growth {d : ℕ} (a : Fin d → ℕ) :
    FiniteGrowth (fun z => (factor a z)⁻¹) := by
  simpa only [factor,prod_inv_distrib] using
    FiniteGrowth.prod univ (fun i (z : ℂ) => (Gammaℝ (z+a i/2))⁻¹)
      (fun i => inv_gamma_growth _)
theorem inv_factor_diff {d : ℕ} (a : Fin d → ℕ) :
    Differentiable ℂ (fun z => (factor a z)⁻¹) := by
  simp only [factor,← prod_inv_distrib]
  exact Differentiable.fun_finsetProd (fun i _ =>
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _))
end
end GLPrime.Smooth.Edge
end

-- Smooth.OrderedGamma
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset
open scoped Topology Real
noncomputable section
theorem plane_ratio {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) : z.re * ‖u‖ ≤ u.re * ‖z‖ := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le he 2) (sq_nonneg z.im)
  have h : (z.re * ‖u‖)^2 ≤ (u.re * ‖z‖)^2 := by
    rw [mul_pow,mul_pow,← sub_add_cancel (‖z‖^2) (z.re^2),sq_norm_sub_sq_re,
      ← sub_add_cancel (‖u‖^2) (u.re^2),sq_norm_sub_sq_re,← him]
    linarith
  exact le_of_sq_le_sq h (mul_nonneg (hz.le.trans he) (norm_nonneg _))
def denominator (z : ℂ) (n : ℕ) : ℝ := ∏ j ∈ range (n+1), ‖z+j‖
theorem denom_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : 0 < denominator z n := by
  apply prod_pos
  intro j _
  exact lt_of_lt_of_le (by simp; linarith [Nat.cast_nonneg (α:=ℝ) j]) (re_le_norm _)
theorem denom_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) (n : ℕ) :
    denominator z.re n * denominator u n ≤ denominator u.re n * denominator z n := by
  simp only [denominator,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro j _
  rw [← ofReal_natCast,← ofReal_add,← ofReal_add u.re,
    Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by
      linarith [Nat.cast_nonneg (α:=ℝ) j])]
  have h := plane_ratio (z:=z+j) (u:=u+j) (by simp; linarith [Nat.cast_nonneg (α:=ℝ) j])
    (by simpa using he) (by simpa using him)
  simpa using h
theorem seq_norm (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq z n‖ = (n:ℝ)^z.re * n.factorial / denominator z n := by
  rw [GammaSeq,norm_div,norm_mul,norm_natCast_cpow_of_pos hn,norm_natCast,norm_prod]; rfl
theorem gamma_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) :
    ‖Gamma z‖ * ‖Gamma u.re‖ ≤ ‖Gamma u‖ * ‖Gamma z.re‖ := by
  apply le_of_tendsto_of_tendsto
    ((GammaSeq_tendsto_Gamma z).norm.mul (GammaSeq_tendsto_Gamma u.re).norm)
    ((GammaSeq_tendsto_Gamma u).norm.mul (GammaSeq_tendsto_Gamma z.re).norm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [seq_norm _ hn,ofReal_re,div_mul_div_comm]
  rw [mul_comm ((n:ℝ)^u.re * n.factorial),mul_comm (denominator u n)]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (denom_pos (by simpa) _) (denom_pos (hz.trans_le he) _))
    ((denom_order hz he him n).trans_eq (mul_comm _ _))
theorem gammaR_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) :
    ‖Gammaℝ z‖ * ‖Gammaℝ u.re‖ ≤ ‖Gammaℝ u‖ * ‖Gammaℝ z.re‖ := by
  simp only [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    div_ofNat_re,neg_re,ofReal_re]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (π^(-u.re/2)),mul_comm (π^(-u.re/2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := gamma_order (z:=z/2) (u:=u/2) (by simp; exact hz)
    (by simp only [div_ofNat_re]; gcongr) (by simp only [div_ofNat_im,div_pow,him])
  simpa using h
end
end GLPrime.Smooth.Smoothed
end

-- Smooth.GammaStrip
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset Edge
open scoped Topology Real ComplexConjugate
noncomputable section
variable {d : ℕ} (a : Fin d → ℕ)
theorem factor_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (factor a) s := by
  have h := (inv_factor_diff a s).inv (inv_ne_zero (factor_ne a hs))
  change DifferentiableAt ℂ ((factor a)⁻¹)⁻¹ s at h
  rwa [inv_inv] at h
theorem factor_order {s w : ℂ} (hs : 0 < s.re) (he : s.re ≤ w.re)
    (him : s.im^2 = w.im^2) :
    ‖factor a s‖ * ‖factor a w.re‖ ≤ ‖factor a w‖ * ‖factor a s.re‖ := by
  simp only [factor,norm_prod,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i _
  have h := gammaR_order (z := s + a i/2) (u := w + a i/2)
    (by simp; linarith [Nat.cast_nonneg (α:=ℝ) (a i)]) (by simpa using he) (by simpa using him)
  simpa using h
theorem factor_div_price :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s w : ℂ, 1/2 ≤ s.re → s.re ≤ w.re → w.re ≤ 3 →
      s.im^2 = w.im^2 → ‖factor a s‖ ≤ A * ‖factor a w‖ := by
  let S := Icc (1/2:ℝ) 3
  have hc : ContinuousOn (fun x : ℝ => factor a x) S := by
    intro x hx
    exact ((factor_diff a (s := x) (by simp; linarith [hx.1])).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 3)).exists_bound_of_continuousOn
    (((inv_factor_diff a).continuous.comp continuous_ofReal).continuousOn)
  refine ⟨|B| * |C|,by positivity,fun s w hs he hw him => ?_⟩
  have h₁ : ‖factor a s.re‖ ≤ |B| := (hB _ ⟨hs,he.trans hw⟩).trans (le_abs_self _)
  have h₂ : ‖(factor a w.re)⁻¹‖ ≤ |C| := (hC _ ⟨hs.trans he,hw⟩).trans (le_abs_self _)
  have hn := factor_ne a (s := w.re) (by simp; linarith)
  have h := mul_le_mul_of_nonneg_right (factor_order a (by linarith) he him)
    (norm_nonneg ((factor a w.re)⁻¹))
  rw [mul_assoc,← norm_mul,mul_inv_cancel₀ hn,norm_one,mul_one,
    mul_assoc] at h
  rw [mul_comm (|B| * |C|)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))
def transform (a : Fin d → ℕ) (z : ℂ) :=
  factor a (1/2+z) * (factor a (1/2-z))⁻¹
theorem transform_mid : PolyAt (transform a) 1 0 0 := by
  intro z hz
  have h : 1/2-z = conj (1/2+z) := by apply Complex.ext <;> simp [hz]
  rw [transform,norm_mul,norm_inv,h,factor_conj,RCLike.norm_conj,pow_zero,mul_one]
  exact le_of_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr (factor_ne _
    (by simp [hz]))))
theorem transform_diff {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ (transform a) z := by
  exact ((factor_diff a (s:=1/2+z) (by simp; linarith)).comp z
    (differentiableAt_const _ |>.add differentiableAt_id)).mul
      ((inv_factor_diff a).differentiableAt.comp z ((differentiableAt_const _).sub differentiableAt_id))
end
end GLPrime.Smooth.Smoothed
end

-- Smooth.GammaTransform
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset Edge
open scoped Topology Real ComplexConjugate
noncomputable section
variable {d D : ℕ} (a : Fin d → ℕ)
theorem factor_shift {s : ℂ} (ha : ∀ i, a i ≤ 24*D) (hs : |s.re| ≤ 1/2)
    (hn : factor a s ≠ 0) :
    ‖factor a (s+2)‖ ≤ ‖factor a s‖ * ((12*D+1)*(1+|s.im|))^d := by
  have h (i : Fin d) : ‖Gammaℝ (s+2+a i/2)‖ ≤
      ‖Gammaℝ (s+a i/2)‖ * ((12*D+1)*(1+|s.im|)) := by
    have hh : (s+(a i:ℂ)/2) ≠ 0 := by
      intro he
      apply hn
      apply prod_eq_zero (mem_univ i)
      rw [he]
      exact Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
    rw [add_right_comm]
    apply (gamma_ratio hh).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₁ : (a i:ℝ) ≤ 24*D := by exact_mod_cast ha i
    have h₂ := norm_add_le s ((a i:ℂ)/2)
    rw [norm_div,norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num] at h₂
    nlinarith [norm_le_abs_re_add_abs_im s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) D)
      (abs_nonneg s.im)]
  rw [factor,factor,norm_prod,norm_prod]
  apply (prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
theorem transform_growth (ha : ∀ i, a i ≤ 24*D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc (0:ℝ) 1, PolyAt (transform a) B d σ := by
  obtain ⟨A,hA,h⟩ := factor_div_price a
  refine ⟨A*(12*D+1)^d,by positivity,fun σ hs z hz => ?_⟩
  rw [transform]
  by_cases hn : factor a (1/2-z) = 0
  · rw [hn,inv_zero,mul_zero,norm_zero]; positivity
  have h₁ : |(1/2-z).re| ≤ 1/2 := by
    rw [sub_re,div_ofNat_re,one_re,hz,abs_le]
    constructor <;> linarith [hs.1,hs.2]
  have h₂ := h (1/2+z) (1/2-z+2) (by simp; linarith [hs.1])
    (by simp; linarith [hs.2]) (by simp; linarith [hs.1]) (by simp)
  have h₃ := (h₂.trans (mul_le_mul_of_nonneg_left (factor_shift a ha h₁ hn) hA))
  rw [sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg,mul_pow] at h₃
  rw [← div_eq_mul_inv,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  exact h₃.trans_eq (by ring)
theorem strip_transform (ha : ∀ i, a i ≤ 24*D) : Strip (transform a) := by
  obtain ⟨B,hB,h⟩ := transform_growth a ha
  exact ⟨fun _ hz => transform_diff a hz.1,B,d,hB,h⟩
theorem kernel_mid (x t : ℝ) : ‖kernel (transform a) x t‖ ≤ momentCost 0 := by
  simpa [kernel] using verticalInt_bound zero_le_one (transform_mid a) x t
theorem kernel_right (ha : ∀ i, a i ≤ 24*D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, ‖kernel (transform a) x t‖ ≤
      C * Real.exp x * (1+|t|)^d := by
  obtain ⟨B,hB,h⟩ := transform_growth a ha
  have := momentCost_nn d
  refine ⟨Real.exp (1/2)*B*momentCost d,by positivity,fun x t => ?_⟩
  rw [(strip_transform a ha).shift]
  apply (verticalInt_bound hB (h _ (right_mem_Icc.mpr zero_le_one)) x t).trans
  rw [one_pow,one_mul,Real.exp_add]
  exact le_of_eq (by ring)
end
end GLPrime.Smooth.Smoothed
end

-- Adjoint.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Complex
open Rankin (archRank argR gammaR)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Zag (arch three omega)
def params (l : ℕ) (u : Bool) : Fin 3 → ℕ := ![if u then 2 else 0,2*(l-1),2*l]
def parity (α : DirichletCharacter ℂ Q) : Bool := decide α.Even
lemma parity_inv : parity α⁻¹ = parity α := by
  apply decide_eq_decide.mpr
  simp only [DirichletCharacter.Even,Rankin.inv_neg]
lemma params_bound (u : Bool) (i : Fin 3) : params l u i ≤ 24 * (l+1) := by
  cases u <;> fin_cases i <;> simp [params] <;> omega
lemma twos (hl : 2 ≤ l) (s : ℂ) :
    (2:ℂ)^(l+1:ℕ) * (4:ℂ)^(-argR l s) =
    4 * (2:ℂ)^(-s) * (2:ℂ)^(-argR l s) := by
  have h := natCast_mul_natCast_cpow 2 2 (argR l s)
  norm_num at h
  have he : (2:ℂ)^(argR l s) = (2:ℂ)^s * 2^(l-1:ℕ) := by
    rw [argR,add_sub_assoc,cpow_add _ _ (by norm_num),← cpow_natCast (2:ℂ) (l-1:ℕ),
      Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
  have ht : (2:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [cpow_neg,h,mul_inv,cpow_neg,cpow_neg,he,show l+1=l-1+2 by omega,pow_add]
  field_simp
  norm_num
lemma gammas (hl : 2 ≤ l) (s : ℂ) :
    (2:ℂ)^(l+1:ℕ) * ((π:ℂ)^(-s) * Gamma s) * gammaR l s =
    Gammaℂ s * Gammaℂ (argR l s) := by
  rw [gammaR,DeltaRankin.twopi,DeltaRankin.twopi]
  linear_combination ((π:ℂ)^(-s)*Gamma s*(π:ℂ)^(-argR l s)*Gamma (argR l s)) * twos l hl s
lemma param_factor (hl : 2 ≤ l) (s : ℂ) :
    Gammaℂ s * Gammaℂ (argR l s) =
    α.gammaFactor s * factor (params l (parity α)) s := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one (argR l s),
    Edge.factor,Fin.prod_univ_three]
  have he : s + ((↑(2*(l-1):ℕ)):ℂ)/2 = argR l s := by
    rw [argR,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one,Nat.cast_ofNat]
    ring
  have ht : s + ((↑(2*l:ℕ)):ℂ)/2 = argR l s+1 := by
    rw [argR,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [show params l (parity α) 2 = 2*l by rfl,show params l (parity α) 1 = 2*(l-1) by rfl,he,ht]
  rcases α.even_or_odd with h|h
  · rw [h.gammaFactor_def]
    simp only [parity,h,decide_true,params,Matrix.cons_val_zero,ite_true,Nat.cast_ofNat,div_self (two_ne_zero : (2:ℂ) ≠ 0)]
    ring
  · rw [h.gammaFactor_def]
    simp only [parity,h.not_even,decide_false,params,Matrix.cons_val_zero,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div,add_zero]
    ring
end GLPrime.Eisen.Adjoint
end
end

-- Adjoint.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Complex
open Rankin (archRank argR gammaR)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Zag (arch three omega)
variable [NeZero Q]
def cost (Q : ℕ) (s : ℂ) := (Q:ℂ)^(-(3*s/2))
lemma cost_arch (s : ℂ) : cost Q s * ((Q*Q:ℕ):ℂ)^s * ((Q:ℂ)^(s/2))⁻¹ = 1 := by
  have hq : (Q:ℂ) ≠ 0 := Zag.q_ne
  rw [cost,Nat.cast_mul,natCast_mul_natCast_cpow,← cpow_add _ _ hq,← cpow_add _ _ hq,
    show -(3*s/2)+(s+s)=s/2 by ring,mul_inv_cancel₀ (Zag.q_power _)]
lemma arch_normalize (hl : 2 ≤ l) (hs : 0 < s.re) :
    (2:ℂ)^(l+1:ℕ) * cost Q s * arch α l s = factor (params l (parity α)) s := by
  have hh := (gammas l hl s).trans (param_factor α l hl s)
  calc
    _ = (cost Q s * ((Q*Q:ℕ):ℂ)^s * ((Q:ℂ)^(s/2))⁻¹) *
      ((2:ℂ)^(l+1:ℕ) * ((π:ℂ)^(-s) * Gamma s) * gammaR l s) * (α.gammaFactor s)⁻¹ := by
      rw [arch,archRank];ring
    _ = _ := by rw [cost_arch,one_mul,hh,mul_right_comm,mul_inv_cancel₀ (Zag.gamma_ne α hs),one_mul]
def J (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  (2:ℂ)^(l+1:ℕ) * cost Q s * three (ξ:=ξ) α l g h s
def freeL (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  J α l g h ξ s * (factor (params l (parity α)) s)⁻¹
def conductor (Q : ℕ) : ℝ := 3*Real.log Q
lemma cost_flip (z : ℂ) :
    cost Q (1/2-z) = cexp (conductor Q * z) * cost Q (1/2+z) := by
  have he : cexp (conductor Q * z) = (Q:ℂ)^(3*z) := by
    rw [cpow_def_of_ne_zero Zag.q_ne,conductor,← ofReal_natCast Q,← ofReal_log (by positivity)]
    push_cast
    congr 1;ring
  rw [he,cost,cost,← cpow_add _ _ Zag.q_ne]
  congr 1
  ring
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem J_eq (hs : 1 < s.re) :
    J α l g h ξ s = factor (params l (parity α)) s * LSeries (mark α (A l g)) s := by
  rw [J,three_series α l g hg h h₂ hα hn hs,← mul_assoc,arch_normalize α l hg.weight
    (zero_lt_one.trans hs)]
theorem L_eq (hs : 1 < s.re) :
    freeL α l g h ξ s = LSeries (mark α (A l g)) s := by
  rw [freeL,J_eq α l g hg h h₂ hα hn hs,mul_right_comm,
    mul_inv_cancel₀ (factor_ne _ (zero_lt_one.trans hs)),one_mul]
theorem J_fe (z : ℂ) :
    J α l g h ξ (1/2-z) = omega α h ξ * cexp (conductor Q * z) * J α⁻¹ l g h ξ (1/2+z) := by
  rw [J,J,Zag.three_reflect α l g hg h h₂ hα hn,show 1-(1/2-z) = 1/2+z by ring,cost_flip]
  ring
theorem L_fe (z : ℂ) (hz : z.re = 1) :
    freeL α l g h ξ (1/2-z) = dual (transform (params l (parity α)))
      (conductor Q) (omega α h ξ) z * LSeries (mark α⁻¹ (A l g)) (1/2+z) := by
  rw [freeL,J_fe α l g hg h h₂ hα hn,
    J_eq α⁻¹ l g hg h h₂ hα.inv (Zag.inv_nonquad α hn)
      (by simp [hz] : 1 < (1/2+z).re),parity_inv,dual,transform]
  ring
end GLPrime.Eisen.Adjoint
end
end

-- Adjoint.Vertical
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Complex
open Rankin (archRank argR gammaR)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Zag (arch three omega)
variable [NeZero Q]
lemma cost_diff (Q : ℕ) [NeZero Q] : Differentiable ℂ (cost Q) := by
  unfold cost
  simp_rw [cpow_def_of_ne_zero Zag.q_ne]
  fun_prop
lemma cost_growth (Q : ℕ) [NeZero Q] : Rankin.Growth (cost Q) := by
  apply Zag.modulus_order Q (fun s => -(3*s/2)) 2 (by norm_num)
  intro s
  norm_num [mul_re]
  nlinarith [neg_le_abs s.re,abs_re_le_norm s,norm_nonneg s]
lemma bound_series (v : ℕ → ℂ) (hv : LSeriesSummable v (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = 3/2 → ‖LSeries v z‖ ≤ C := by
  refine ⟨∑' n, ‖LSeries.term v (3/2) n‖, tsum_nonneg (fun n => norm_nonneg _),fun z hz => ?_⟩
  apply tsum_of_norm_bounded hv.norm.hasSum
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hz,div_ofNat_re]
  norm_num
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem free_diff : Differentiable ℂ (freeL α l g h ξ) :=
  (((differentiable_const _).mul (cost_diff Q)).mul
    (Zag.three_entire α l g hg h h₂ hα hn)).mul (inv_factor_diff _)
theorem free_growth : FiniteGrowth (freeL α l g h ξ) := by
  obtain ⟨B,hB,hb⟩ := ((Rankin.growth_const ((2:ℂ)^(l+1:ℕ))).mul (cost_growth Q)).mul
    (Zag.three_growth α l g hg h h₂ hα hn)
  have hf : FiniteGrowth (J α l g h ξ) := ⟨B,2,hB,hb⟩
  exact hf.mul (inv_factor_growth _)
theorem lower_edge : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = -(1/2:ℝ) →
    ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 := by
  obtain ⟨B,hB,hb⟩ := bound_series _ (A_sum α⁻¹ l g hg (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := transform_growth _ (params_bound l (parity α))
  refine ⟨Real.exp (conductor Q) * D * 2^3 * B,by positivity,fun z hz => ?_⟩
  let v := 1/2-z
  have hv : v.re = 1 := by simp [v,hz];norm_num
  have hm := L_fe α l g hg h h₂ hα hn v hv
  rw [show 1/2-v = z by dsimp [v];ring] at hm
  rw [hm,dual,norm_mul,norm_mul,norm_mul,Zag.norm_omega α h ξ hα,one_mul,norm_exp,
    re_ofReal_mul,hv,mul_one]
  have h₁ : 1+|v.im| ≤ 2 * ‖z+2‖ := by
    have hh := abs_im_le_norm (z+2)
    simp only [v,sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg]
    simp at hh
    linarith [slope_size hz.ge]
  have h₂' := hd 1 (by simp) v hv
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hD)) (Real.exp_pos _).le)
    (hb _ (show (1/2+v).re = 3/2 by simp [hv];norm_num)) (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)
end GLPrime.Eisen.Adjoint
end
end

-- General.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
structure Data (Q : ℕ) [NeZero Q] where
  v : ℍ → Row → ℂ
  zero : ∀ z, v z 0 = 0
  cont : ∀ r, Continuous (fun z => v z r)
  decay : ∀ A : SL, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r (z : ℍ), ‖v (A • z) r‖ ≤ C * Real.exp (-a*z.im)
variable [NeZero Q] (F : Data Q) (A : SL)
def theta (z : ℍ) (u : ℝ) :=
  ∑' r, F.v z r * (DeltaRankin.gauss z (u/(Q:ℝ)) r:ℂ)
theorem theta_meas :
    Measurable (fun p : ℍ × ℝ => theta F p.1 p.2) := by
  unfold theta
  refine Measurable.tsum fun r => ?_
  apply Measurable.mul ((F.cont r).measurable.comp measurable_fst)
  apply Complex.measurable_ofReal.comp
  unfold DeltaRankin.gauss DeltaRankin.Q
  fun_prop
theorem theta_measurable :
    Measurable (fun p : ℍ × ℝ => theta F (A • p.1) p.2) :=
  tile_measurable A _ (theta_meas F)
set_option maxHeartbeats 600000 in
theorem theta_bound {a C : ℝ} (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 0 < u) :
    ‖theta F (A • z) u‖ ≤ C * Real.exp (-a*z.im) *
      (Real.exp (-(u/((Q:ℕ):ℝ)/z.im)/2) * (2*z.im^2*((u/((Q:ℕ):ℝ))^2)⁻¹)) *
      ThetaReflection.mass := by
  let v := u/((Q:ℕ):ℝ)
  have hq := NeZero.pos Q
  have hv0 : 0 < v := by unfold v; positivity
  let B := Real.exp (-(v/z.im)/2) * (2*z.im^2*(v^2)⁻¹)
  have hw : HasSum (fun r => ThetaReflection.weight (moveEquiv A r)) ThetaReflection.mass :=
    (moveEquiv A).hasSum_iff.mpr ThetaReflection.weight_sum.hasSum
  refine tsum_of_norm_bounded (hw.mul_left
    (C * Real.exp (-a*z.im) * B)) (fun r => ?_)
  rw [norm_mul,Complex.norm_real]
  by_cases hr : r = 0
  · rw [hr,F.zero,norm_zero,zero_mul]
    unfold B ThetaReflection.weight
    positivity
  have hnz : moveEquiv A r ≠ 0 := by
    have hh : moveEquiv A 0 = 0 := by change move _ _ = _;simp [move]
    exact fun he => hr ((moveEquiv A).injective (he.trans hh.symm))
  have he : DeltaRankin.gauss (A • z) v r = ThetaReflection.summand z v (moveEquiv A r) := by
    rw [ThetaReflection.summand,ite_eq_right (show moveEquiv A r ≠ (0,0) from hnz),DeltaRankin.gauss,Q_move,DeltaRankin.Q,UpperHalfPlane.coe_im]
    congr 1
    ring
  have ht : ‖DeltaRankin.gauss (A • z) v r‖ ≤ B * ThetaReflection.weight (moveEquiv A r) :=
    he ▸ ThetaReflection.term_bound (fd_in_dom hz) hv0 (moveEquiv A r)
  rw [mul_assoc _ B]
  exact mul_le_mul (hv r z) ht (norm_nonneg _) (by positivity)
def thetaJ (s : ℂ) (z : ℍ) (u : ℝ) := (u:ℂ)^(s-1) * theta F (A • z) u
def thetaHalf (s : ℂ) (z : ℍ) := ∫ u : ℝ in Ioi 1, thetaJ F A s z u
def halfM (s : ℂ) := ∫ z in ModularGroup.fdo, thetaHalf F A s z
def thetaMajor (Q : ℕ) (a C : ℝ) (z : ℍ) :=
  (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass) * (z.im^2 * Real.exp (-(a/2)*z.im))
def growthRate (Q : ℕ) (a : ℝ) := 6 + ((Q:ℕ):ℝ) / a
theorem thetaJ_meas (s : ℂ) : Measurable (Function.uncurry (thetaJ F A s)) := by
  apply Measurable.mul _ (theta_measurable F A)
  change Measurable (fun p : ℍ × ℝ => (p.2:ℂ)^(s-1))
  fun_prop
theorem thetaHalf_meas (s : ℂ) : Measurable (thetaHalf F A s) :=
  ((thetaJ_meas F A s).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ)))).measurable
theorem major_integral (Q : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (thetaMajor Q a C) ModularGroup.fdo := by
  have hi := fd_estimate (half_pos ha) (t:=2) (by norm_num)
  refine (hi.integrable.const_mul (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass)).congr
    (.of_forall fun z => ?_)
  simp only [thetaMajor,Real.rpow_two]
theorem growthRate_pos (Q : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ growthRate Q a := by
  unfold growthRate
  positivity
set_option maxHeartbeats 600000 in
theorem thetaJ_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖thetaJ F A s z u‖ ≤ ThetaReflection.growth (growthRate Q a) s *
      (thetaMajor Q a C z * (u^2)⁻¹) := by
  have hn : (0:ℝ) < ((Q:ℕ):ℝ) := by exact_mod_cast NeZero.pos Q
  have hc := scale_exponent hu ha z.im_pos hn s
  have ht := theta_bound F A hC hv hz (lt_trans zero_lt_one hu)
  rw [thetaJ,norm_mul]
  refine (mul_le_mul hc ht (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq ?_
  let w := u/((Q:ℕ):ℝ)/z.im
  have h₁ : Real.exp (w/2) * Real.exp (-w/2) = 1 := by
    rw [← Real.exp_add,show w/2 + -w/2 = 0 by ring,Real.exp_zero]
  have h₂ : Real.exp (a*z.im/2) * Real.exp (-a*z.im) = Real.exp (-(a/2)*z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold thetaMajor growthRate
  rw [← h₂,div_pow,inv_div]
  unfold w at h₁
  linear_combination
    (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass * z.im^2 *
      Real.exp (a*z.im/2) * Real.exp (-a*z.im) * (u^2)⁻¹ *
      ThetaReflection.growth (6+((Q:ℕ):ℝ)/a) s) * h₁
set_option maxHeartbeats 500000 in
theorem thetaHalf_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    Differentiable ℂ (fun s => thetaHalf F A s z) ∧
      ∀ s, ‖thetaHalf F A s z‖ ≤ ThetaReflection.growth (growthRate Q a) s *
        thetaMajor Q a C z := by
  have hm (s : ℂ) : Measurable (thetaJ F A s z) :=
    by
      have hz' : Measurable (fun u : ℝ => (z,u)) := measurable_prodMk_left
      have hm' := (thetaJ_meas F A s).comp hz'
      simpa only [Function.comp_def,Function.uncurry] using hm'
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (1:ℝ)), Differentiable ℂ (fun s => thetaJ F A s z u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    unfold thetaJ
    apply Differentiable.mul_const
    exact ((differentiable_id.sub (differentiable_const (1:ℂ))).const_cpow (.inl hu0))
  have hi := ThetaReflection.integrate_entire (fun s => thetaJ F A s z)
    (fun u : ℝ => thetaMajor Q a C z * (u^2)⁻¹) (growthRate Q a) (growthRate_pos Q ha)
    (ThetaReflection.inv_square.1.const_mul (thetaMajor Q a C z)) hm hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => thetaJ_bound F A ha hC hv hz hu)
  refine ⟨hi.2.1,fun s => ?_⟩
  simpa only [thetaHalf,integral_const_mul,ThetaReflection.inv_square.2,mul_one] using hi.2.2 s
theorem halfM_entire :
    (∀ s, IntegrableOn (thetaHalf F A s) ModularGroup.fdo) ∧
    Differentiable ℂ (halfM F A) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖halfM F A s‖ ≤ ThetaReflection.growth B s := by
  obtain ⟨a,C,ha,hC,hv⟩ := F.decay A
  have hd {z : ℍ} (hz : z ∈ ModularGroup.fd) := thetaHalf_bound F A ha hC hv hz
  have H := ThetaReflection.integrate_entire (thetaHalf F A) (thetaMajor Q a C)
    (growthRate Q a) (growthRate_pos Q ha) (major_integral Q ha C)
    (thetaHalf_meas F A)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).1)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).2)
  let D := ∫ z in ModularGroup.fdo, thetaMajor Q a C z
  refine ⟨H.1,H.2.1,growthRate Q a + |D|,add_nonneg (growthRate_pos Q ha) (abs_nonneg _),fun s => ?_⟩
  apply (H.2.2 s).trans
  unfold ThetaReflection.growth
  rw [add_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  exact (le_abs_self D).trans ((le_mul_of_one_le_right (abs_nonneg D) hb).trans
    (by linarith only [Real.add_one_le_exp (|D| * (1+‖s‖)^2)]))
end GLPrime.Eisen.General
end
end

-- General.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] (F : Data Q) (A : SL)
theorem V_sum (z : ℍ) {w : Row → ℂ} (hw : Summable w) :
    Summable fun r => F.v z r * w r := by
  obtain ⟨a,C,_,_,h⟩ := F.decay 1
  simp only [one_smul] at h
  refine Summable.of_norm_bounded (hw.norm.mul_left (C * Real.exp (-a*z.im))) fun r => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
theorem theta_series_convergence (z : ℍ) {s : ℂ} (hs : 1 < s.re)
    {N : ℝ} (hn : 0 < N) :
    Summable fun r => ‖F.v z r‖ / (DeltaRankin.Q z r/N)^s.re := by
  obtain ⟨a,C,ha,hC,hv⟩ := F.decay 1
  simp only [one_smul] at hv
  refine Summable.of_nonneg_of_le (fun r => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (q_nn z r) hn.le) _)) (fun r => ?_)
    ((DeltaRankin.qsum z hs).mul_left (C * Real.exp (-a*z.im) * N^s.re))
  rw [Real.div_rpow (q_nn z r) hn.le,div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv r z) (by positivity))
    (Real.rpow_nonneg (q_nn z r) _)).trans_eq ?_
  ring
theorem theta_sum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun r => F.v z r * Real.exp (-π * (DeltaRankin.Q z r/((Q:ℕ):ℝ)) * u))
      (theta F z u) := by
  have hn : 0 < Q := NeZero.pos Q
  have h := V_sum F z (Complex.summable_ofReal.mpr
    (DeltaRankin.gsum z (div_pos hu (by positivity : (0:ℝ) < ((Q:ℕ):ℝ)))))
  refine h.hasSum.congr_fun (fun r => ?_)
  unfold DeltaRankin.gauss
  rw [show -π * (DeltaRankin.Q z r/((Q:ℕ):ℝ)) * u =
    -π * DeltaRankin.Q z r * (u/((Q:ℕ):ℝ)) by ring]
theorem theta_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1) * theta F z u) (Ioi 0) ∧
    mellin (theta F z) s =
      ((π:ℂ)^(-s) * Gamma s * ((Q:ℕ):ℂ)^s) * ∑' r, F.v z r * qinv z s r := by
  have hn : (0:ℝ) < ((Q:ℕ):ℝ) := by exact_mod_cast NeZero.pos Q
  have hi := DeltaRankin.mellinPi (p:=fun r => DeltaRankin.Q z r/((Q:ℕ):ℝ))
    (a:=fun r => F.v z r) (F:=theta F z) (s:=s) (fun r => by
      by_cases hr : r = 0
      · exact .inl (by rw [hr,F.zero])
      exact .inr (div_pos (DeltaRankin.qpos z hr) hn))
    (zero_lt_one.trans hs) (fun t ht => theta_sum F z ht)
    (theta_series_convergence F z hs hn)
  refine ⟨hi.1,hi.2.trans ?_⟩
  conv_rhs => rw [mul_assoc ((π:ℂ)^(-s)*Gamma s),← tsum_mul_left]
  congr 1
  refine tsum_congr fun r => ?_
  by_cases hr : r = 0
  · simp [hr,F.zero]
  rw [qinv,ite_eq_right hr,ofReal_div,div_cpow_ofReal_nonneg (q_nn z r) hn.le,ofReal_natCast,div_div_eq_mul_div]
  ring
end GLPrime.Eisen.General
end
end

-- General.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
structure Dual (F H : Data Q) (ω : ℂ) : Prop where
  norm : ‖ω‖ = 1
  refl : ∀ z : ℍ, ∀ v : ℝ, 0 < v → theta F z v⁻¹ = (v:ℂ) * (ω * theta H z v)
theorem Dual.symm (h : Dual F H ω) : Dual H F ω⁻¹ := by
  refine ⟨by rw [norm_inv,h.norm,inv_one],fun z v hv => ?_⟩
  have hn := norm_pos_iff.mp (show 0 < ‖ω‖ by rw [h.norm];norm_num)
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have ht := h.refl z _ (inv_pos.mpr hv)
  rw [inv_inv,ofReal_inv] at ht
  rw [ht]
  field_simp
variable (A : SL)
def completeR (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :=
  halfM F A s + ω * halfM H A (1-s)
theorem completeR_reflect (h : Dual F H ω) (s : ℂ) :
    completeR F H ω A s = ω * completeR H F ω⁻¹ A (1-s) := by
  have hn := norm_pos_iff.mp (show 0 < ‖ω‖ by rw [h.norm];norm_num)
  rw [completeR,completeR,mul_add,mul_inv_cancel_left₀ hn,sub_sub_cancel,add_comm]
theorem completeR_entire (F H : Data Q) (ω : ℂ) : Differentiable ℂ (completeR F H ω A) := by
  unfold completeR
  apply Differentiable.add (halfM_entire F A).2.1
  apply Differentiable.const_mul
  exact (halfM_entire H A).2.1.comp (f:=fun s : ℂ => 1-s) ((differentiable_const _).sub differentiable_id)
theorem completeR_growth (h : Dual F H ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖completeR F H ω A s‖ ≤ Real.exp (B * (1 + ‖s‖)^2) := by
  obtain ⟨B,hB,hv⟩ := (halfM_entire F A).2.2
  obtain ⟨C,hC,k⟩ := (halfM_entire H A).2.2
  refine ⟨1+(B+4*C),by positivity,fun s => ?_⟩
  unfold completeR
  apply (norm_add_le _ _).trans
  rw [norm_mul,h.norm,one_mul]
  refine (add_le_add (hv s) (k (1-s))).trans ?_
  have hw : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  have hw' : 1+‖1-s‖ ≤ 2*(1+‖s‖) := by
    have hh := norm_sub_le (1:ℂ) s
    rw [norm_one] at hh
    linarith [norm_nonneg s]
  let E := Real.exp ((B+4*C)*(1+‖s‖)^2)
  have hb : ThetaReflection.growth B s ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hc : ThetaReflection.growth C (1-s) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hu := pow_le_pow_left₀ (by positivity) hw' 2
    linarith only [mul_le_mul_of_nonneg_left hu hC,mul_nonneg hB (sq_nonneg (1+‖s‖))]
  refine (add_le_add hb hc).trans ?_
  rw [← two_mul,add_mul,one_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hw,Real.add_one_le_exp ((1+‖s‖)^2)]) (Real.exp_pos _).le
end GLPrime.Eisen.General
end
end

-- General.Lattice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (matrix label Label lift)
open Fold (Period mask mult restricted)
variable [NeZero q] {J : ℍ → ℂ}
def Pattern (F : Data Q) (q : ℕ) [NeZero q] (s : ℂ) (J : ℍ → ℂ) :=
  ∀ (G : SL) (z : ℍ), (∑' n : ℕ, ∑ b : Bool,
    F.v z (DeltaRankin.signN n b • bottom G) *
      (((G • z).im:ℂ)^s * (1 / ((n:ℂ)+1)^(2*s)))) = 2 * (mask (label q G) * J (G • z))
theorem lattice_eq (hp : Pattern F q s J)
    (z : ℍ) (hs : 1 < s.re) :
    (∑' r, F.v z r * qinv z s r) = 2 * Fold.restricted q J z := by
  let f := fun r : Row => F.v z r * qinv z s r
  have hsupp : Function.support f ⊆ Set.range DeltaRankin.vec := by
    intro r hr
    exact DeltaRankin.vsurj r (by intro e; simp [Function.mem_support,f,qinv,e] at hr)
  have hh : Summable (f ∘ DeltaRankin.vec) :=
    (V_sum F z (qinv_sum z hs)).comp_injective DeltaRankin.vinj
  change (∑' r, f r) = _
  rw [← DeltaRankin.vinj.tsum_eq hsupp,← Function.comp_def,hh.tsum_prod,Fold.restricted,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [(hh.prod_factor r).tsum_prod]
  refine Eq.trans ?_ (hp (matrix r) z)
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [Function.comp_apply,f,qinv_vec]
  simp only [vec_eq,DM.act]
def arch (Q : ℕ) (s : ℂ) := (π:ℂ)^(-s) * Gamma s * (Q:ℂ)^s
theorem thetaJ_inv (A : SL) (h : Dual F H ω) (z : ℍ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    |-(u^2)⁻¹| • thetaJ F A s z u⁻¹ =
    ω * thetaJ H A (1-s) z u := by
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [thetaJ,thetaJ,h.refl _ _ hu,abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹),
    Complex.real_smul,ofReal_inv,ofReal_pow,ofReal_inv,inv_cpow_ofReal_nonneg hu.le,
    cpow_sub _ _ hu',cpow_one,show 1-s-1 = -s by ring,cpow_neg]
  have hs : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
  field_simp
def joined (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) (z : ℍ) :=
  thetaHalf F A s z + ω * thetaHalf H A (1-s) z
theorem unfolded (A : SL) (h : Dual F H ω) (hp : Pattern F q s J) (hs : 1 < s.re) (z : ℍ) :
    joined F H ω A s z = arch Q s * (2 * Fold.restricted q J (A • z)) := by
  obtain ⟨hi,hm⟩ := theta_mellin F (A • z) hs
  rw [arch,← lattice_eq hp _ hs,← hm]
  change _ = ∫ u in Ioi (0:ℝ), thetaJ F A s z u
  change IntegrableOn (thetaJ F A s z) (Ioi 0) at hi
  rw [split_zero _ hi,joined,thetaHalf,thetaHalf,← integral_const_mul]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  exact fun u hu => (thetaJ_inv A h z s (zero_lt_one.trans hu)).symm
end GLPrime.Eisen.General
end
end

-- General.Completion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (matrix label Label lift)
open Fold (Period mask mult restricted)
variable [NeZero q] {J : ℍ → ℂ}
def completed (q : ℕ) [NeZero q] (F H : Data Q) (ω : ℂ) (s : ℂ) :=
  (∑ c : Label q, completeR F H ω (lift c) s) / (2 * Fold.mult q)
theorem symmetry (q : ℕ) [NeZero q] (h : Dual F H ω) (s : ℂ) :
    completed q F H ω s = ω * completed q H F ω⁻¹ (1-s) := by
  rw [completed,completed,← mul_div_assoc,mul_sum]
  exact congrArg (· / (2 * Fold.mult q)) (sum_congr rfl fun c _ =>
    completeR_reflect (lift c) h s)
theorem entire (q : ℕ) [NeZero q] (F H : Data Q) (ω : ℂ) :
    Differentiable ℂ (completed q F H ω) := by
  intro s
  unfold completed
  exact (DifferentiableAt.fun_sum (fun c _ => completeR_entire (lift c) F H ω s)).div_const _
theorem growth (q : ℕ) [NeZero q] (h : Dual F H ω) : Growth (completed q F H ω) :=
  (growth_sum univ (fun c : Label q => completeR F H ω (lift c)) (fun c =>
    completeR_growth (lift c) h)).scale _
theorem joined_int (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :
    IntegrableOn (joined F H ω A s) ModularGroup.fdo :=
  ((halfM_entire F A).1 s).add (((halfM_entire H A).1 (1-s)).integrable.const_mul _)
theorem joined_eq (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :
    completeR F H ω A s = ∫ z in ModularGroup.fdo, joined F H ω A s z := by
  rw [completeR,halfM,halfM,← integral_const_mul,← integral_add
    ((halfM_entire F A).1 s) (((halfM_entire H A).1 (1-s)).integrable.const_mul _)]
  rfl
theorem completed_eq (h : Dual F H ω) (hs : 1 < s.re)
    (hj : Pattern F q s J) (ht : Continuous J) (hp : Period J)
    (hi : IntegrableOn J unitHorocycleStrip) :
    completed q F H ω s = arch Q s * ∫ z in unitHorocycleStrip, J z := by
  rw [completed,← (DeltaRankin.unfoldInt ht hp hi).2,div_eq_iff
    (mul_ne_zero two_ne_zero (Fold.mult_pos q))]
  simp_rw [joined_eq F H ω _ s]
  rw [← integral_finsetSum _ (fun c _ => joined_int F H ω (lift c) s),
    ← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [Fold.ae_sum ht hp hi] with z hz
  simp_rw [unfolded _ h hj hs]
  rw [← mul_sum,← mul_sum,hp.total q hz]
  ring
end GLPrime.Eisen.General
end
end

-- General.CRT
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
def times (a : ZMod M) (x : Cells M) : Cells M := (a*x.1,a*x.2)
def front (Q M : ℕ) (x : Cells (Q*M)) : Cells Q :=
  (firstMod Q M x.1,firstMod Q M x.2)
def back (Q M : ℕ) (x : Cells (Q*M)) : Cells M :=
  (lastMod Q M x.1,lastMod Q M x.2)
lemma fibers (h : Q.Coprime M) (f : Cells Q → ℂ) (g : Cells M → ℂ) :
    (∑ x : Cells (Q*M), f (front Q M x)*g (back Q M x)) =
      (∑ i, f i)*(∑ j, g j) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=f),Fintype.sum_prod_type (f:=g)]
  rw [← new_fibers h (fun a => ∑ b, f (a,b)) (fun a => ∑ b, g (a,b))]
  refine sum_congr rfl fun a _ => ?_
  exact new_fibers h (fun b => f (firstMod Q M a,b)) (fun b => g (lastMod Q M a,b))
def scaleBoth (u : (ZMod M)ˣ) : Equiv.Perm (Cells M) :=
  Equiv.prodCongr u.mulLeft u.mulLeft
def tensor (f : Cells Q → ℂ) (g : Cells M → ℂ) (x : Cells (Q*M)) :=
  f (front Q M x)*g (back Q M x)
theorem hat_tensor (h : Q.Coprime M) (f : Cells Q → ℂ) (g : Cells M → ℂ)
    (x : Cells (Q*M)) :
    hat (tensor f g) x =
    hat (fun u => f (times (M:ZMod Q) u)) (front Q M x) *
      hat (fun u => g (times (Q:ZMod M) u)) (back Q M x) := by
  let a : ZMod (Q*M) := (Q:ZMod (Q*M))+M
  let e := scaleBoth (scale_unit h).unit
  have he (b : Cells (Q*M)) : e b = times a b := rfl
  have h₁ (b : Cells (Q*M)) : front Q M (e b) = times (M:ZMod Q) (front Q M b) := by
    simp only [he,times,front,a,map_mul,map_add,map_natCast,ZMod.natCast_self,zero_add]
  have h₂ (b : Cells (Q*M)) : back Q M (e b) = times (Q:ZMod M) (back Q M b) := by
    simp only [he,times,back,a,map_mul,map_add,map_natCast,ZMod.natCast_self,add_zero]
  rw [hat,← Equiv.sum_comp e (fun b => stdAddChar (bracket b x) * tensor f g b),hat,hat,← fibers h]
  refine sum_congr rfl fun b _ => ?_
  have hb : bracket (e b) x = a * bracket b x := by simp [he,times,bracket];ring
  rw [hb,tensor,h₁,h₂,show stdAddChar (a*bracket b x) = _ from split_std (bracket b x)]
  simp only [bracket,front,back,map_sub,map_mul]
  ring
end GLPrime.Eisen.General
end
end

-- General.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ}
def rowAct (H : Label M) (x : Cells M) : Cells M :=
  (x.1 * H.val 0 0 + x.2 * H.val 1 0,x.1 * H.val 0 1 + x.2 * H.val 1 1)
def lastRow (H : Label M) : Cells M := (H.val 1 0,H.val 1 1)
lemma rowAct_mul (H J : Label M) (x : Cells M) :
    rowAct J (rowAct H x) = rowAct (H*J) x := by
  change _ = (x.1 * (H.val.val * J.val.val) 0 0 + x.2 * (H.val.val * J.val.val) 1 0,
    x.1 * (H.val.val * J.val.val) 0 1 + x.2 * (H.val.val * J.val.val) 1 1)
  ext <;> simp [rowAct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
lemma lastRow_mul (H J : Label M) :
    lastRow (H*J) = rowAct J (lastRow H) := by
  change ((H.val.val * J.val.val) 1 0,(H.val.val * J.val.val) 1 1) = _
  simp [rowAct,lastRow,Matrix.mul_apply,Fin.sum_univ_two]
lemma rowAct_one (x : Cells M) : rowAct 1 x = x := by
  change (x.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 0 + x.2 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0,
    x.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 1 + x.2 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 1) = _
  simp
def permute (H : Label M) : Equiv.Perm (Cells M) where
  toFun := rowAct H
  invFun := rowAct H⁻¹
  left_inv x := by rw [rowAct_mul,mul_inv_cancel,rowAct_one]
  right_inv x := by rw [rowAct_mul,inv_mul_cancel,rowAct_one]
lemma bracket_row (H : Label M) (x y : Cells M) :
    bracket (rowAct H x) (rowAct H y) = bracket x y := by
  have h := H.val.property
  rw [Matrix.det_fin_two] at h
  simp only [bracket,rowAct]
  linear_combination (x.1*y.2-x.2*y.1)*h
lemma times_row (H : Label M) (v : ZMod M) (x : Cells M) :
    rowAct H (times v x) = times v (rowAct H x) := by
  ext <;> simp only [rowAct,times] <;> ring
def first (v : ZMod M) (x : Cells M) : Cells M := (v*x.1,x.2)
def shift (u : (ZMod M)ˣ) : Equiv.Perm (Cells M) :=
  Equiv.prodCongr (u*u).mulLeft u.mulLeft
lemma shift_pair (u : (ZMod M)ˣ) (a x : Cells M) :
    bracket (shift u a) (times ((u⁻¹).val^2) (first u.val x)) = bracket a x := by
  change bracket (u.val*u.val*a.1,u.val*a.2) _ = _
  simp only [bracket,times,first]
  linear_combination ((u.val*(u⁻¹).val+1)*(a.1*x.2-a.2*x.1)) * u.mul_inv
def fixed (b : Cells M → ℂ) (H : Label M) (q : ℕ) (x : Cells M) :=
  b (rowAct H (first (q:ZMod M) x))
variable [NeZero M]
def dual (u : (ZMod M)ˣ) (b : Cells M → ℂ) (x : Cells M) :=
  hat b (times ((u⁻¹).val^2) x) / M
theorem hat_fixed (h : Q.Coprime M) (b : Cells M → ℂ) (H : Label M) (x : Cells M) :
    hat (fun a => fixed b H Q (times (Q:ZMod M) a)) x =
      M * fixed (dual (ZMod.unitOfCoprime Q h) b) H Q x := by
  let u := ZMod.unitOfCoprime Q h
  have ht : u.val = (Q:ZMod M) := rfl
  rw [fixed,dual,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0),
    hat,hat,← Equiv.sum_comp ((shift u).trans (permute H)) (fun a =>
      stdAddChar (bracket a (times ((u⁻¹).val^2) (rowAct H (first (Q:ZMod M) x)))) * b a)]
  refine sum_congr rfl fun a _ => ?_
  have he : first (Q:ZMod M) (times (Q:ZMod M) a) = shift u a := by
    change (Q*(Q*a.1),(Q:ZMod M)*a.2) = (u.val*u.val*a.1,u.val*a.2)
    rw [ht,mul_assoc]
  change _ = stdAddChar (bracket (rowAct H (shift u a)) _) * b (rowAct H (shift u a))
  rw [fixed,he,← times_row,bracket_row,← ht,shift_pair]
end GLPrime.Eisen.General
end
end

-- General.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (K : Label M → ZMod Q → ℂ)
def block (x : Cells (Q*M)) : ℂ :=
  ∑ H : Label M, tensor (Function.uncurry (kernel α δ (K H))) (fixed b₀ H Q) x
def sign (M : ℕ) := α M ^ 2 * root α δ
omit [NeZero M] in
theorem sign_norm (h : Q.Coprime M) (ha : α.IsPrimitive) : ‖sign α δ M‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime M Q).mpr h.symm
  have he : ‖α M‖ = 1 := α.unit_norm_eq_one hu.unit
  rw [sign,norm_mul,norm_pow,he,root_norm ha,one_pow,one_mul]
lemma hat_part (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (H : Label M) (x : Cells (Q*M)) :
    hat (tensor (Function.uncurry (kernel α (ξ.changeLevel hn) (K H))) (fixed b₀ H Q)) x =
    ((Q*M:ℕ):ℂ) * sign α (ξ.changeLevel hn) M *
      tensor (Function.uncurry (kernel α⁻¹ (ξ.changeLevel hn) (K H)))
        (fixed (dual (ZMod.unitOfCoprime Q h) b₀) H Q) x := by
  rw [hat_tensor h,hat_fixed h]
  have ht (y : Cells Q) :
      hat (fun u => Function.uncurry (kernel α (ξ.changeLevel hn) (K H)) (times (M:ZMod Q) u)) y =
      α M ^ 2 * (factor α (ξ.changeLevel hn) * kernel α⁻¹ (ξ.changeLevel hn) (K H) y.1 y.2) := by
    rw [hat,Fintype.sum_prod_type,← scalar hn hd ha]
    simp only [times,Function.uncurry,hom,dft,mul_sum,bracket]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ht,sign,Rankin.root,tensor,Nat.cast_mul]
  simp only [Function.uncurry]
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  field_simp
theorem hat_block (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (x : Cells (Q*M)) :
    hat (block α (ξ.changeLevel hn) b₀ K) x =
    ((Q*M:ℕ):ℂ) * sign α (ξ.changeLevel hn) M *
      block α⁻¹ (ξ.changeLevel hn) (dual (ZMod.unitOfCoprime Q h) b₀) K x := by
  unfold hat block
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun H _ => hat_part α b₀ K h hn hd ha H x
lemma block_row (c d : ℤ) :
    block α δ b₀ K (rowMod (Q*M) (c,d)) =
      ∑ H : Label M, kernel α δ (K H) c d * b₀ (rowAct H (rowMod M ((Q:ℤ)*c,d))) := by
  simp only [block,tensor,Function.uncurry,front,back,fixed,first,rowMod,map_intCast,
    Int.cast_mul,Int.cast_natCast]
end GLPrime.Eisen.General
end
end

-- General.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
def Rapid (f : ℍ → ℂ) :=
  ∀ A : SL, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ z : ℍ, ‖f (A • z)‖ ≤ C * Real.exp (-a*z.im)
lemma Rapid.const_mul {f : ℍ → ℂ} (h : Rapid f) (c : ℂ) : Rapid (fun z => c * f z) := by
  intro A
  obtain ⟨a,C,ha,hC,ht⟩ := h A
  refine ⟨a,(‖c‖+1)*C,ha,by positivity,fun z => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (by linarith) (ht z) (norm_nonneg _) (by positivity)
lemma Rapid.sum {ι : Type*} [Fintype ι] {f : ι → ℍ → ℂ} (h : ∀ i, Rapid (f i)) :
    Rapid (fun z => ∑ i, f i z) := by
  intro A
  by_cases hi : Nonempty ι
  · choose a C ha hC ht using fun i => h i A
    obtain ⟨i,_,hh⟩ := exists_min_image univ a univ_nonempty
    refine ⟨a i,∑ j, C j,ha i,sum_pos (fun j _ => hC j) univ_nonempty,fun z => ?_⟩
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => (ht j z).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (hh j hj)) z.im_pos.le)) (hC j).le
  have : IsEmpty ι := not_nonempty_iff.mp hi
  exact ⟨1,1,one_pos,one_pos,fun z => by simp only [sum_of_isEmpty,norm_zero];positivity⟩
lemma Rapid.uniform {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℍ → ℂ}
    (h : ∀ i, Rapid (f i)) (A : SL) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ i (z : ℍ), ‖f i (A • z)‖ ≤ C * Real.exp (-a*z.im) := by
  choose a C ha hC ht using fun i => h i A
  obtain ⟨i,_,hh⟩ := exists_min_image univ a univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ C univ_nonempty
  refine ⟨a i,C j,ha i,hC j,fun u z => (ht u z).trans ?_⟩
  exact mul_le_mul (hj u (mem_univ _)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hh u (mem_univ _))) z.im_pos.le)) (Real.exp_pos _).le (hC j).le
structure Test (Q M : ℕ) where
  K : ℍ → Label M → ZMod Q → ℂ
  cont : ∀ H t, Continuous (fun z => K z H t)
  decay : ∀ H t, Rapid (fun z => K z H t)
variable (T : Test Q M)
lemma block_rapid (x : Cells (Q*M)) : Rapid (fun z => block α δ b₀ (T.K z) x) := by
  unfold block tensor Function.uncurry kernel
  refine Rapid.sum fun H => ?_
  simp only [mul_comm _ (fixed ..)]
  exact Rapid.const_mul (Rapid.const_mul (Rapid.sum (fun t => (T.decay H t).const_mul _)) _) _
lemma block_cont (x : Cells (Q*M)) : Continuous (fun z => block α δ b₀ (T.K z) x) := by
  unfold block tensor Function.uncurry kernel
  exact continuous_finsetSum _ fun H _ => (continuous_const.mul
    (continuous_finsetSum _ fun t _ => continuous_const.mul (T.cont H t))).mul continuous_const
end GLPrime.Eisen.General
end
end

-- General.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
def ZeroAt (Q : ℕ) (b₀ : Cells M → ℂ) := 1 < Q ∨ b₀ 0 = 0
def value (z : ℍ) (r : Row) :=
  if (Q:ℤ) ∣ r.1 then block α δ b₀ (T.K z) (rowMod (Q*M) (r.1/(Q:ℤ),r.2)) else 0
theorem value_eq (z : ℍ) (c d : ℤ) :
    value α δ b₀ T z (Q*c,d) = block α δ b₀ (T.K z) (rowMod (Q*M) (c,d)) := by
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simp only [value,dvd_mul_right,ite_true,Int.mul_ediv_cancel_left _ hq]
lemma value_zero (hb : ZeroAt Q b₀) (z : ℍ) : value α δ b₀ T z 0 = 0 := by
  rw [show (0:Row) = (Q*(0:ℤ),(0:ℤ)) by rw [mul_zero];rfl,value_eq,block_row]
  apply sum_eq_zero
  intro H _
  rcases hb with hq|hb
  · have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.mpr (by omega)
    simp [kernel,MulChar.map_nonunit (α*δ⁻¹) (show ¬IsUnit (0:ZMod Q) by simp)]
  have h : rowAct H (rowMod M ((Q:ℤ)*0,0)) = 0 := by simp [rowAct,rowMod,Prod.mk_zero_zero]
  rw [h,hb,mul_zero]
def rows (hb : ZeroAt Q b₀) : Data (Q*(Q*M)) where
  v := value α δ b₀ T
  zero := value_zero α δ b₀ T hb
  cont r := by
    unfold value
    split
    · exact block_cont _ _ _ _ _
    exact continuous_const
  decay A := by
    obtain ⟨a,C,ha,hC,h⟩ := Rapid.uniform (block_rapid α δ b₀ T) A
    refine ⟨a,C,ha,hC,fun r z => ?_⟩
    unfold value
    split
    · exact h _ _
    rw [norm_zero];positivity
theorem gauss_scale (M : ℕ) (z : ℍ) (v : ℝ) (r : Row) :
    DeltaRankin.gauss z (v/((Q*(Q*M):ℕ):ℝ)) (compress Q r) =
      DeltaRankin.gauss (dil Q z) (v/((Q*M:ℕ):ℝ)) r := by
  rw [show v/((Q*(Q*M):ℕ):ℝ) = (v/(M:ℝ))/((Q*Q:ℕ):ℝ) by
    simp only [Nat.cast_mul,div_div];ring,
    scaled_gauss,Nat.cast_mul,div_div,mul_comm (M:ℝ)]
theorem compress_theta (b₀ : Cells M → ℂ) (hb : ZeroAt Q b₀) (z : ℍ) (v : ℝ) :
    theta (rows α δ b₀ T hb) z v =
      ∑' r, cellGauss (block α δ b₀ (T.K z)) (dil Q z) v r := by
  have he : Function.support (fun r => value α δ b₀ T z r *
      (DeltaRankin.gauss z (v/((Q*(Q*M):ℕ):ℝ)) r:ℂ)) ⊆ Set.range (compress Q) := by
    rintro ⟨c,d⟩ h
    by_cases hc : (Q:ℤ) ∣ c
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨(a,d),rfl⟩
    exact (h (by simp [value,hc])).elim
  rw [theta]
  simp only [rows]
  rw [← compress_inj.tsum_eq he]
  refine tsum_congr fun r => ?_
  rw [gauss_scale,compress,value_eq]
  rfl
end GLPrime.Eisen.General
end
end

-- General.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
variable {F H : Cells Q → ℂ} {ω : ℂ}
lemma partial_dual (h : ∀ x, hat F x = (Q:ℂ)*ω*H x) (m l : ZMod Q) :
    along F m l = ω * along H l m := by
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne Q : (Q:ℂ) ≠ 0)
  rw [← along_hat,← mul_assoc,along,along,mul_sum]
  exact sum_congr rfl fun b _ => by rw [h,mul_left_comm]
theorem exchange (h : ∀ x, hat F x = (Q:ℂ)*ω*H x) (w : ℍ) (hv : 0 < v) :
    (∑' r, cellGauss F w v⁻¹ r) = (v:ℂ) * (ω * ∑' r, cellGauss H w v r) := by
  have hw : (∑' m : ℤ, ∑' l : ℤ, cellWave F w v⁻¹ m l) =
      ω * ∑' l : ℤ, ∑' m : ℤ, cellWave H w v l m := by
    rw [← (cellWave_sum H w hv).tsum_comm,← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [cellWave,partial_dual h,wave_swap,inv_inv,cellWave,mul_assoc]
  rw [sum_gaussian _ _ (inv_pos.mpr hv),sum_gaussian _ _ hv,
    hw,rowScale,rowScale,DeltaRankin.rootinv _ v hv]
  ring
theorem reflection (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (hb : ZeroAt Q b₀) (hc : ZeroAt Q (dual (ZMod.unitOfCoprime Q h) b₀)) :
    Dual (rows α (ξ.changeLevel hn) b₀ T hb)
      (rows α⁻¹ (ξ.changeLevel hn) (dual (ZMod.unitOfCoprime Q h) b₀) T hc)
      (sign α (ξ.changeLevel hn) M) := by
  refine ⟨sign_norm _ _ h ha,fun z v hv => ?_⟩
  rw [compress_theta,compress_theta]
  exact exchange (hat_block α b₀ (T.K z) h hn hd ha) (dil Q z) hv
end GLPrime.Eisen.General
end
end

-- General.Content
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
theorem content (z : ℍ) (x : ℤ) (r : Row) :
    value α δ b₀ T z (x • r) = α x ^ 2 * value α δ (fun y => b₀ (times (x:ZMod M) y)) T z r := by
  rcases r with ⟨c,d⟩
  have he : x • ((c,d):Row) = (x*c,x*d) := by simp
  rw [he]
  by_cases hc : (Q:ℤ) ∣ c
  · obtain ⟨a,rfl⟩ := hc
    rw [mul_left_comm x,value_eq,value_eq,block_row,block_row,mul_sum]
    refine sum_congr rfl fun H _ => ?_
    have hv : rowMod M (Q*(x*a),x*d) = times (x:ZMod M) (rowMod M (Q*a,d)) := by
      simp only [rowMod,times,Int.cast_mul,Int.cast_natCast,mul_left_comm (Q:ZMod M) x]
    rw [Int.cast_mul,Int.cast_mul,hom,hv,times_row,mul_assoc]
  · rw [show value α δ (fun y => b₀ (times (x:ZMod M) y)) T z (c,d) = 0 by simp [value,hc],mul_zero]
    unfold value
    split
    next h =>
      change (Q:ℤ) ∣ x*c at h
      have hn : ¬ IsUnit (x:ZMod Q) := by
        intro hu
        apply hc
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
        rw [Int.cast_mul] at h
        exact hu.mul_left_cancel (h.trans (mul_zero _).symm)
      simp only [block_row,kernel,Int.cast_mul x d,map_mul (α * δ⁻¹),MulChar.map_nonunit _ hn,
        zero_mul,mul_zero,sum_const_zero]
    · rfl
end GLPrime.Eisen.General
end
end

-- General.Lifts
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin hiding S
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
def subgroup (N M : ℕ) : Subgroup SL where
  carrier := {G | ∃ Y : SL, label N Y = 1 ∧ label M Y = label M G}
  one_mem' := ⟨1,map_one _,rfl⟩
  mul_mem' := by
    rintro g h ⟨X,hX,hg⟩ ⟨Y,hY,hh⟩
    exact ⟨X*Y,by rw [map_mul,hX,hY,mul_one],by rw [map_mul,map_mul,hg,hh]⟩
  inv_mem' := by
    rintro G ⟨X,hX,h⟩
    exact ⟨X⁻¹,by rw [map_inv,hX,inv_one],by rw [map_inv,map_inv,h]⟩
omit [NeZero M] in
lemma subgroup_conj (G : SL) (h : H ∈ subgroup N M) : G * H * G⁻¹ ∈ subgroup N M := by
  obtain ⟨X,hX,h⟩ := h
  exact ⟨G * X * G⁻¹,by rw [map_mul,map_mul,hX,mul_one,map_inv,mul_inv_cancel],
    by rw [map_mul,map_mul,map_mul,map_mul,h]⟩
omit [NeZero M] in
lemma subgroup_T (h : N.Coprime M) : T ∈ subgroup N M := by
  obtain ⟨v,u,he⟩ := h.isCoprime
  have hv : ((v*N:ℤ):ZMod M) = 1 := by
    rw [show (v*N:ℤ) = 1-u*M by linear_combination he]
    simp [ZMod.natCast_self]
  have hN : ((v*N:ℤ):ZMod N) = (↑(0:ℤ):ZMod N) := by simp [ZMod.natCast_self]
  refine ⟨trans (v*N),?_,?_⟩
  · simpa only [DM.trans,zpow_zero,map_one] using (trans_iff N _ _).mpr hN
  simpa only [DM.trans,zpow_one] using (trans_iff M _ 1).mpr (hv.trans Int.cast_one.symm)
omit [NeZero M] in
lemma subgroup_S (h : N.Coprime M) : S ∈ subgroup N M := by
  have ht := (subgroup N M).inv_mem (subgroup_T h)
  have he : T⁻¹ * (S*T⁻¹*S⁻¹) * T⁻¹ = S := by decide
  exact he ▸ (subgroup N M).mul_mem ((subgroup N M).mul_mem ht (subgroup_conj S ht)) ht
omit [NeZero M] in
theorem exists_lift (h : N.Coprime M) (g : Label M) :
    ∃ Y : SL, label N Y = 1 ∧ label M Y = g := by
  have hle : ⊤ ≤ subgroup N M := by
    rw [← SpecialLinearGroup.SL2Z_generators]
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with hx|hx
    · rw [hx]; exact subgroup_S h
    rw [Set.mem_singleton_iff.mp hx];exact subgroup_T h
  obtain ⟨Y,hY,hg⟩ := hle (show lift g ∈ (⊤ : Subgroup SL) from trivial)
  exact ⟨Y,hY,hg.trans (DM.label_lift g)⟩
def pick (h : N.Coprime M) (g : Label M) := (exists_lift h g).choose
omit [NeZero M] in
lemma pick_spec (h : N.Coprime M) (g : Label M) :
    label N (pick h g) = 1 ∧ label M (pick h g) = g := (exists_lift h g).choose_spec
end GLPrime.Eisen.General
end
end

end Ogp01AnglesFixedProof
end SignedDelta
