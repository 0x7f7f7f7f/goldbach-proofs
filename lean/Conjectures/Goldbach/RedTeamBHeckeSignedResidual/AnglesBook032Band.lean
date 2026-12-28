import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook031Quartic
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book032Band, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Band.Fourier
section
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Real ComplexConjugate
noncomputable section
variable (m₀ : Datum) (h₀ : Mask)
def phase (x t : ℝ) : ℂ := cexp (-(1/2)*x^2+t*I*x)
def constant (n : ℕ) := coeff m₀ n * raw n * mass
def factor (a t u r : ℝ) : ℂ := cexp ((a:ℂ)^2 + (↑(t+u+2*r):ℂ)*I*a)
def sep (p : ℕ × ℕ) : ℝ := Real.log p.1 - Real.log p.2
def optical (a r : ℝ) (p : ℕ × ℕ) :=
  cexp ((a:ℂ)*sep p) * wave r (sep p)
theorem direct_eq (x t : ℝ) (n : ℕ) :
    direct m₀ x t n = constant m₀ n * phase (x-Real.log n) t := by
  rw [direct,sample_one,constant,phase,gauss,wave,exp_add,ofReal_exp]
  push_cast
  ring
theorem factor_norm (a t u r : ℝ) : ‖factor a t u r‖ = Real.exp (a^2) := by
  rw [factor,norm_exp,← ofReal_pow]
  simp [sq]
theorem phase_pair (x y a t u r : ℝ) :
    cexp ((a:ℂ)*(y-x:ℝ)) * wave r (y-x) * (conj (phase x t)*phase y u) =
      factor a t u r * (conj (phase (x+a) (t+r)) * phase (y-a) (u+r)) := by
  simp only [wave,phase,factor,← exp_conj,map_add,map_mul,map_pow,conj_ofReal,conj_I,
    map_neg,map_div₀,map_one,map_ofNat,← exp_add]
  push_cast
  congr 1
  ring
theorem optical_product (p : ℕ × ℕ) (a r x t u : ℝ) :
    optical a r p * product (direct m₀ x t) (tinted m₀ h₀ x u) p =
      factor a t u r * product (direct m₀ (x+a) (t+r)) (tinted m₀ h₀ (x-a) (u+r)) p := by
  simp only [product,tinted,Mask.apply,direct_eq,map_mul,optical]
  have he := phase_pair (x-Real.log p.1) (x-Real.log p.2) a t u r
  rw [show x-Real.log p.2-(x-Real.log p.1) = sep p by unfold sep; ring,
    show x-Real.log p.1+a = x+a-Real.log p.1 by ring,
    show x-Real.log p.2-a = x-a-Real.log p.2 by ring] at he
  linear_combination conj (constant m₀ p.1) * constant m₀ p.2 * h₀ p.2 * he
theorem optical_norm (a r : ℝ) (p : ℕ × ℕ) :
    ‖optical a r p‖ = Real.exp (a * sep p) := by
  rw [optical,norm_mul,wave_norm,mul_one,norm_exp]
  simp
theorem translate_norm (p : ℕ × ℕ) (a x t u : ℝ) :
    Real.exp (a*sep p) * ‖product (direct m₀ x t) (tinted m₀ h₀ x u) p‖ =
      Real.exp (a^2) * ‖product (direct m₀ (x+a) t) (tinted m₀ h₀ (x-a) u) p‖ := by
  simpa only [norm_mul,optical_norm,factor_norm,add_zero] using
    congrArg norm (optical_product m₀ h₀ p a 0 x t u)
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Real ComplexConjugate Classical
noncomputable section
variable (m₀ : Datum) (h₀ : Mask)
def mode (T a : ℝ) (p : ℕ × ℕ) (v : ℝ) :=
  spec (window T) v * optical a (rate T v) p
def summand (j : ℕ) (T a x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :=
  if p.1 ≡ p.2 [MOD j] then mode T a p v * product (direct m₀ x t) (tinted m₀ h₀ x u) p else 0
def side (j : ℕ) (T a x t u : ℝ) (v : ℝ) :=
  spec (window T) v * factor a t u (rate T v) *
    corr j (direct m₀ (x+a) (t+rate T v)) (tinted m₀ h₀ (x-a) (u+rate T v))
variable {T : ℝ}
theorem mode_int (hT : 0 < T) (a : ℝ) (p : ℕ × ℕ) : Integrable (mode T a p) := by
  have hm := (window_bound hT).spec_int
  have hc : Continuous (mode T a p) := by
    apply (window_bound hT).spec_cont.mul
    unfold optical wave rate
    fun_prop
  apply (hm.norm.mul_const (Real.exp (a*sep p))).mono' hc.aestronglyMeasurable
  exact .of_forall fun v => by rw [mode,norm_mul,optical_norm]
theorem summand_int (hT : 0 < T) (j : ℕ) (a x t u : ℝ) (p : ℕ × ℕ) :
    Integrable (summand m₀ h₀ j T a x t u p) := by
  unfold summand
  by_cases h : p.1 ≡ p.2 [MOD j]
  · simp only [ite_eq_left h]
    exact (mode_int hT a p).mul_const _
  simpa only [ite_eq_right h] using! (show Integrable (fun _ : ℝ => (0:ℂ)) from integrable_zero _ _ _)
theorem mode_norm (T a : ℝ) (p : ℕ × ℕ) (v : ℝ) :
    ‖mode T a p v‖ = ‖spec (window T) v‖ * Real.exp (a*sep p) := by
  rw [mode,norm_mul,optical_norm]
theorem summand_norm (j : ℕ) (T a x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :
    ‖summand m₀ h₀ j T a x t u p v‖ =
      ‖spec (window T) v‖ * Real.exp (a^2) *
      (if p.1 ≡ p.2 [MOD j] then ‖product (direct m₀ (x+a) t) (tinted m₀ h₀ (x-a) u) p‖ else 0) := by
  rw [summand]
  split
  · rw [norm_mul,mode_norm,mul_assoc,translate_norm,mul_assoc]
  rw [norm_zero,mul_zero]
theorem summand_sum (j : ℕ) (T a x t u : ℝ) :
    Summable (fun p => ∫ v : ℝ, ‖summand m₀ h₀ j T a x t u p v‖) := by
  simp_rw [summand_norm,integral_mul_const]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le _ _ (product_sum (direct_sum m₀ (x+a) t) (tinted_sum m₀ h₀ (x-a) u)).norm
  · intro p; split <;> positivity
  intro p
  split
  · exact le_rfl
  exact norm_nonneg _
theorem side_series (j : ℕ) (T a x t u v : ℝ) :
    (∑' p, summand m₀ h₀ j T a x t u p v) = side m₀ h₀ j T a x t u v := by
  rw [side,corr,← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [summand]
  split
  · rw [mode,mul_assoc,optical_product,mul_assoc]
  rw [mul_zero]
theorem side_total (hT : 0 < T) (j : ℕ) (a x t u : ℝ) :
    HasSum (fun p => ∫ v : ℝ, summand m₀ h₀ j T a x t u p v) (∫ v : ℝ, side m₀ h₀ j T a x t u v) := by
  have h := hasSum_integral_of_summable_integral_norm (summand_int m₀ h₀ hT j a x t u)
    (summand_sum m₀ h₀ j T a x t u)
  simpa only [side_series] using h
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex MeasureTheory Filter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Topology Real ComplexConjugate Classical
noncomputable section
variable (m₀ : Datum) (h₀ : Mask)
def kernelAt (j : ℕ) (T x t u : ℝ) (p : ℕ × ℕ) :=
  if p.1 ≡ p.2 [MOD j] then
    bell (argD T (sep p))^2 * product (direct m₀ x t) (tinted m₀ h₀ x u) p else 0
def complement (j : ℕ) (T x t u : ℝ) := ∑' p, kernelAt m₀ h₀ j T x t u p
variable {T : ℝ}
theorem modes_eq (hT : 0 < T) (p : ℕ × ℕ) :
    (∫ v : ℝ, mode T 4 p v + mode T (-4) p v + mode T 0 p v + mode T 0 p v) =
      bell (argD T (sep p))^2 := by
  rw [window_formula hT,divide_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [mode,optical,ofReal_neg,ofReal_ofNat,ofReal_zero,zero_mul,exp_zero]
  ring
def sideSum (j : ℕ) (T x t u : ℝ) :=
  (∫ v : ℝ, side m₀ h₀ j T 4 x t u v) + (∫ v : ℝ, side m₀ h₀ j T (-4) x t u v) +
    (∫ v : ℝ, side m₀ h₀ j T 0 x t u v) + ∫ v : ℝ, side m₀ h₀ j T 0 x t u v
set_option maxHeartbeats 800000 in
theorem complement_total (hT : 0 < T) (j : ℕ) (x t u : ℝ) :
    HasSum (kernelAt m₀ h₀ j T x t u) (sideSum m₀ h₀ j T x t u) := by
  have h₁ := side_total m₀ h₀ hT j 4 x t u
  have h₂ := side_total m₀ h₀ hT j (-4) x t u
  have h₀' := side_total m₀ h₀ hT j 0 x t u
  apply (((h₁.add h₂).add h₀').add h₀').congr_fun
  intro p
  have hi := summand_int m₀ h₀ hT j 4 x t u p
  have hi' := summand_int m₀ h₀ hT j (-4) x t u p
  have hz := summand_int m₀ h₀ hT j 0 x t u p
  rw [kernelAt,← integral_add hi hi',← integral_add (hi.fun_add hi') hz,
    ← integral_add ((hi.fun_add hi').fun_add hz) hz]
  by_cases h : p.1 ≡ p.2 [MOD j]
  · simp only [summand,ite_eq_left h,← add_mul,integral_mul_const,modes_eq hT]
  simp [summand,h]
theorem complement_eq (hT : 0 < T) (j : ℕ) (x t u : ℝ) :
    complement m₀ h₀ j T x t u = sideSum m₀ h₀ j T x t u :=
  (complement_total m₀ h₀ hT j x t u).tsum_eq
theorem kernelAt_diag (j n : ℕ) (T x t u : ℝ) : kernelAt m₀ h₀ j T x t u (n,n) = 0 := by
  simp [kernelAt,sep,argD,distC,bell]
  norm_num
theorem kernelAt_real (j : ℕ) (T x t u : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    kernelAt m₀ h₀ j T x t u (m,n) =
      if m ≡ n [MOD j] then bell (↑(T^2 * (((m:ℝ)-n)^2 / (m*n))))^2 *
        product (direct m₀ x t) (tinted m₀ h₀ x u) (m,n) else 0 := by
  rw [kernelAt,sep]
  simpa only using congrArg (fun z => if m ≡ n [MOD j] then
    bell z ^ 2 * product (direct m₀ x t) (tinted m₀ h₀ x u) (m,n) else 0)
    (argD_real (by positivity : (0:ℝ) < m) (by positivity : (0:ℝ) < n) T)
end
end GLPrime.Eisen.Quartic.Band
end

-- Band.Dyadic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
def discount (ε : ℝ) (n : ℕ) := ((2:ℝ)^(-ε))^n
def fund (ε : ℝ) := 1 + ∑' n, discount ε n
lemma discount_sum (hε : 0 < ε) : Summable (discount ε) :=
  summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_neg_of_pos hε))
lemma fund_pos (ε : ℝ) : 0 < fund ε := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun n => by unfold discount;positivity)
lemma discount_le (n : ℕ) (hε : 0 < ε) (hX : (2:ℝ)^n ≤ X) (a : ℝ) :
    X^(a+ε) / X^(a+2*ε) ≤ discount ε n := by
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  rw [← Real.rpow_sub hx,show a+ε-(a+2*ε) = -ε by ring,discount,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hX (by linarith)
def pot (G : ℕ → ℕ → ℝ) (j : ℕ) := ∑' n, G j n
structure Allocation (G : ℕ → ℕ → ℝ) (A₀ : ℕ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  nn : ∀ j n, 0 ≤ G j n
  cap : ∀ J : ℕ, 1 ≤ J → 0 ≤ A₀ J
  sum : ∀ J : ℕ, 1 ≤ J → ∀ n : ℕ, ∑ j ∈ Icc 1 J, G j n ≤ A₀ J * discount ε n
lemma Allocation.summable (h : Allocation G A₀ ε) (hj : 1 ≤ j) : Summable (G j) := by
  refine Summable.of_nonneg_of_le (h.nn j) (fun n => ?_)
    ((discount_sum h.pos).mul_left (A₀ j))
  exact (single_le_sum (f:=fun i => G i n) (fun i _ => h.nn i _) (mem_Icc.mpr
    ⟨hj,le_rfl⟩)).trans (h.sum j hj n)
lemma Allocation.bound (h : Allocation G A₀ ε) (hj : 1 ≤ j) (n : ℕ) : G j n ≤ pot G j :=
  (h.summable hj).le_tsum n (fun i _ => h.nn j i)
lemma Allocation.total (h : Allocation G A₀ ε) (hJ : 1 ≤ J) :
    ∑ j ∈ Icc 1 J, pot G j ≤ A₀ J * fund ε := by
  have hs (j) (hj : j ∈ Icc 1 J) := h.summable (mem_Icc.mp hj).1
  unfold pot
  rw [← Summable.tsum_finsetSum hs]
  refine ((summable_sum hs).tsum_le_tsum (h.sum J hJ)
    ((discount_sum h.pos).mul_left (A₀ J))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (h.cap J hJ)
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Clock
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
lemma Allocation.pot_nn (h : Allocation G A₀ ε) (j : ℕ) : 0 ≤ pot G j :=
  tsum_nonneg (h.nn j)
def timeWeight (ε x : ℝ) (j n : ℕ) :=
  squareMass m₀ j x (2^n)/(1+(2:ℝ)^n)^(2+2*ε)
def timeCap (ε C x : ℝ) (J : ℕ) :=
  C*Real.exp (ε*x)*(J:ℝ)^(1+ε)
lemma time_alloc (hε : 0 < ε) (hC : 0 < C) (hc : ClassBound m₀ ε C) (hx : 0 ≤ x) :
    Allocation (timeWeight m₀ ε x) (timeCap ε C x) ε := by
  refine ⟨hε,fun j n => div_nonneg (integral_nonneg fun _ => squares_nn _ _)
    (by positivity),fun J _ => by unfold timeCap;positivity,fun J hJ n => ?_⟩
  unfold timeWeight
  rw [← Finset.sum_div]
  have h := div_le_div_of_nonneg_right (hc J (2^n) x hJ (by positivity) hx)
    (by positivity : 0 ≤ (1+(2:ℝ)^n)^(2+2*ε))
  refine h.trans ?_
  have hh := discount_le n hε (le_add_of_nonneg_left one_pos.le) 2
  unfold timeCap
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*Real.exp (ε*x)*(J:ℝ)^(1+ε)))
lemma squareMass_mono (hj : 1 ≤ j) (h : T ≤ Y) (x : ℝ) :
    squareMass m₀ j x T ≤ squareMass m₀ j x Y :=
  setIntegral_mono_set (squares_cont m₀ hj x).integrableOn_Icc
    (.of_forall fun _ => squares_nn _ _) (.of_forall (Set.Icc_subset_Icc (neg_le_neg h) h))
lemma time_le (hε : 0 < ε) (hC : 0 < C) (hc : ClassBound m₀ ε C)
    (hx : 0 ≤ x) (hj : 1 ≤ j) (hT : 0 < T) :
    squareMass m₀ j x T ≤
      pot (timeWeight m₀ ε x) j * (3:ℝ)^(2+2*ε) * (1+T)^(2+2*ε) := by
  have h := time_alloc m₀ hε hC hc hx
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1+T) (by norm_num : (1:ℝ)<2)
  have ht : T ≤ (2:ℝ)^(n+1) := by linarith
  have he : 1+(2:ℝ)^(n+1) ≤ 3*(1+T) := by rw [pow_succ]; linarith
  refine (squareMass_mono m₀ hj ht x).trans ?_
  have hv := h.bound hj (n+1)
  rw [timeWeight,div_le_iff₀ (by positivity)] at hv
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    he (by positivity)) (h.pot_nn _))
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Moduli
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
def modulusWeight (ε x : ℝ) (j n : ℕ) :=
  if j ≤ 2^n then pot (timeWeight m₀ ε x) j / ((2:ℝ)^n)^(1+2*ε) else 0
def modulusCap (ε C x : ℝ) (_ : ℕ) := C*Real.exp (ε*x)*fund ε
lemma modulus_alloc (hε : 0 < ε) (hC : 0 < C) (hc : ClassBound m₀ ε C) (hx : 0 ≤ x) :
    Allocation (modulusWeight m₀ ε x) (modulusCap ε C x) ε := by
  have h := time_alloc m₀ hε hC hc hx
  have hv := fund_pos ε
  refine ⟨hε,?_,fun J _ => by unfold modulusCap;positivity,fun J hJ n => ?_⟩
  · intro j n
    unfold modulusWeight
    split_ifs
    · exact div_nonneg (h.pot_nn _) (by positivity)
    exact le_rfl
  unfold modulusWeight
  rw [← sum_filter,← Finset.sum_div]
  have hh : (Icc 1 J).filter (fun j => j ≤ 2^n) ⊆ Icc 1 (2^n) := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hb⟩
  have ht := (sum_le_sum_of_subset_of_nonneg hh (f:=pot (timeWeight m₀ ε x))
    (fun j _ _ => h.pot_nn j)).trans (h.total (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))))
  rw [timeCap,Nat.cast_pow,Nat.cast_ofNat] at ht
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  unfold modulusCap
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (discount_le n hε le_rfl 1)
      (by positivity : 0 ≤ C*Real.exp (ε*x)*fund ε))
lemma modulus_le (hε : 0 < ε) (hC : 0 < C) (hc : ClassBound m₀ ε C)
    (hx : 0 ≤ x) (hj : 1 ≤ j) :
    pot (timeWeight m₀ ε x) j ≤ pot (modulusWeight m₀ ε x) j * (2:ℝ)^(1+2*ε) * (j:ℝ)^(1+2*ε) := by
  have h := modulus_alloc m₀ hε hC hc hx
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (by exact_mod_cast hj : 1 ≤ (j:ℝ)) (by norm_num : (1:ℝ)<2)
  have ht : j ≤ 2^(n+1) := by exact_mod_cast hu.le
  have he : (2:ℝ)^(n+1) ≤ 2*j := by rw [pow_succ];linarith
  have hv := h.bound hj (n+1)
  rw [modulusWeight,ite_eq_left ht,div_le_iff₀ (by positivity)] at hv
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    he (by positivity)) (h.pot_nn _))
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Account
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
structure Costs (ε x : ℝ) (H : ℕ → ℝ) : Prop where
  nn : ∀ j : ℕ, 0 ≤ H j
  price : ∀ j : ℕ, 1 ≤ j → ∀ T : ℝ, 0 < T →
    squareMass m₀ j x T ≤ H j * (j:ℝ)^(1+2*ε)*(1+T)^(2+2*ε)
def Costed (ε C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∃ H, Costs m₀ ε x H ∧
    ∀ J : ℕ, ∑ j ∈ Icc 1 J, H j ≤ C*Real.exp (ε*x)
lemma costed (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C, 0 < C ∧ Costed m₀ ε C := by
  obtain ⟨D,hD,h⟩ := all_classes m₀ hε he
  let K := (2:ℝ)^(1+2*ε)*3^(2+2*ε)
  have hK : 0 < K := by unfold K; positivity
  have ht := fund_pos ε
  refine ⟨K*D*fund ε*fund ε,by positivity,fun x hx => ?_⟩
  have hm := modulus_alloc m₀ hε hD h hx
  let H := fun j => K*pot (modulusWeight m₀ ε x) j
  refine ⟨H,⟨fun j => mul_nonneg hK.le (hm.pot_nn j),fun j hj T hT => ?_⟩,fun J => ?_⟩
  · refine (time_le m₀ hε hD h hx hj hT).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (modulus_le m₀ hε hD h hx hj) (by positivity))
      (by positivity)).trans_eq ?_
    unfold H K
    ring
  by_cases hj : J = 0
  · rw [hj,Icc_eq_empty_of_lt (by decide),sum_empty];positivity
  unfold H
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hm.total (Nat.pos_of_ne_zero hj)) hK.le).trans_eq ?_
  unfold modulusCap
  ring
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Slices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
def costAt (n : ℕ) := (n:ℝ)^3*Real.exp (-1)^n
lemma costAt_nn (n : ℕ) : 0 ≤ costAt n := by unfold costAt;positivity
lemma costAt_sum : Summable costAt :=
  summable_pow_mul_geometric_of_norm_lt_one 3
    (by rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff];norm_num)
def FourierCost := Real.exp 1 * (1+∑' n, costAt n)
lemma FourierCost_pos : 0 < FourierCost :=
  mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg one_pos (tsum_nonneg costAt_nn))
def slice (U : ℝ → ℝ) (n : ℕ) (v : ℝ) :=
  (Real.exp 1 * Real.exp (-1)^n) * (win n).indicator U v
lemma slice_nn (hn : ∀ v, 0 ≤ U v) (n : ℕ) (v : ℝ) : 0 ≤ slice U n v :=
  mul_nonneg (by positivity) (Set.indicator_nonneg (fun x _ => hn x) _)
lemma slice_int (hc : Continuous U) (n : ℕ) : Integrable (slice U n) := by
  have h : IntegrableOn U (win n) := hc.integrableOn_Icc
  exact (integrable_indicator_iff measurableSet_Icc |>.mpr h).const_mul _
lemma slice_cap (hb : ∀ n : ℕ, 1 ≤ n → (∫ v in win n, U v) ≤ B*(n:ℝ)^3)
    (n : ℕ) (hn : 1 ≤ n) : (∫ v, slice U n v) ≤ B*Real.exp 1 * costAt n := by
  unfold slice
  rw [integral_const_mul,integral_indicator (show MeasurableSet (win n) from measurableSet_Icc)]
  refine (mul_le_mul_of_nonneg_left (hb n hn) (by positivity)).trans_eq ?_
  unfold costAt;ring
lemma slice_cover (hn : ∀ v, 0 ≤ U v) {v : ℝ} (hv : v ∈ win n) :
    tail v * U v ≤ ∑ k ∈ Icc 1 (n+1), slice U k v := by
  let j := ⌊|v|⌋₊ + 1
  have h₁ : j ∈ Icc 1 (n+1) :=
    mem_Icc.mpr ⟨by unfold j;omega,Nat.succ_le_succ
      (Nat.floor_le_of_le (abs_le.mpr hv))⟩
  have hj : |v| < j := by simpa only [j,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one |v|
  refine le_trans ?_ (single_le_sum (f:=fun k => slice U k v)
    (fun k _ => slice_nn hn k v) h₁)
  rw [slice,Set.indicator_of_mem (show v ∈ win j from abs_le.mp hj.le),tail,
    ← Real.exp_nat_mul,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hn v)
  dsimp [j]
  push_cast
  linarith [Nat.floor_le (abs_nonneg v)]
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Exhaust
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
lemma integral_slice (hU : Continuous U) (hn : ∀ v, 0 ≤ U v) (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, 1 ≤ n → (∫ v in win n, U v) ≤ B*(n:ℝ)^3)
    (hf : ∀ v, ‖F v‖ ≤ tail v * U v) (n : ℕ) :
    ‖∫ v in win n, F v‖ ≤ FourierCost * B := by
  let S := Icc 1 (n+1)
  have hi : Integrable (fun v => ∑ k ∈ S, slice U k v) :=
    integrable_finsetSum S (fun k _ => slice_int hU k)
  have hh : 0 ≤ᵐ[volume] fun v => ∑ k ∈ S, slice U k v :=
    .of_forall fun v => sum_nonneg fun k _ => slice_nn hn k v
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s:=win n)) ?_).trans
    ((setIntegral_le_integral hi hh).trans ?_)
  · filter_upwards [ae_restrict_mem (show MeasurableSet (win n) from measurableSet_Icc)] with v hv
    exact (hf v).trans (slice_cover hn hv)
  rw [integral_finsetSum S (fun k _ => slice_int hU k)]
  refine (sum_le_sum (s:=S) (fun k hk => slice_cap hb k (mem_Icc.mp hk).1)).trans ?_
  rw [← Finset.mul_sum,FourierCost,mul_comm _ B,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((costAt_sum.sum_le_tsum _ (fun i _ => costAt_nn i)).trans
    (le_add_of_nonneg_left one_pos.le)) (by positivity)
theorem exponential (hU : Continuous U) (hn : ∀ v, 0 ≤ U v) (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, 1 ≤ n → (∫ v in win n, U v) ≤ B*(n:ℝ)^3)
    (hf : ∀ v, ‖F v‖ ≤ tail v * U v) :
    ‖∫ v, F v‖ ≤ FourierCost * B := by
  by_cases hi : Integrable F
  · have ht := intervalIntegral_tendsto_integral hi
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    refine le_of_tendsto' ht.norm fun n => ?_
    change ‖∫ x in -(n:ℝ)..(n:ℝ), F x‖ ≤ FourierCost * B
    rw [intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg n)),
      ← integral_Icc_eq_integral_Ioc]
    exact integral_slice hU hn hB hb hf n
  rw [integral_undef hi,norm_zero]
  exact mul_nonneg FourierCost_pos.le hB
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Affine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
lemma affine_exact (hY : 0 < Y) (hX : 0 < X) (t : ℝ) (U : ℝ → ℝ) :
    (∫ v in win X, U (t+Y*v)) =
      Y⁻¹ * ∫ u in Set.Icc (t+Y*(-X)) (t+Y*X), U u := by
  unfold win
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hX.le),
    intervalIntegral.integral_comp_mul_left (fun v => U (t+v)) hY.ne',
    intervalIntegral.integral_comp_add_left U,
    intervalIntegral.integral_of_le (add_le_add_right
      (mul_le_mul_of_nonneg_left (neg_le_self hX.le) hY.le) t),smul_eq_mul]
lemma affine_bound (hY : 0 < Y) (hX : 0 < X) (t : ℝ)
    (hc : Continuous U) (hn : ∀ v, 0 ≤ U v) :
    (∫ v in win X, U (t+Y*v)) ≤ Y⁻¹ * ∫ u in win (|t|+Y*X), U u := by
  rw [affine_exact hY hX]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set hc.integrableOn_Icc (.of_forall hn) (.of_forall
    (Set.Icc_subset_Icc (by rw [mul_neg];linarith [neg_abs_le t]) (by linarith [le_abs_self t])))
def width (T : ℝ) := 2*π*scale T
lemma width_one (T : ℝ) : 1 ≤ width T := by
  have h := Real.pi_gt_three
  exact one_le_mul_of_one_le_of_one_le (by linarith) (scale_one _)
lemma width_pos (T : ℝ) : 0 < width T := zero_lt_one.trans_le (width_one _)
lemma rate_width (T v : ℝ) : rate T v = width T*v := by unfold rate width;ring
def height (t : ℝ) := 1+|t|
lemma height_one (t : ℝ) : 1 ≤ height t := le_add_of_nonneg_right (abs_nonneg _)
lemma height_pos (t : ℝ) : 0 < height t := zero_lt_one.trans_le (height_one _)
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
lemma width_step (hε : 0 < ε) (he : ε ≤ 1/2) (t : ℝ) (hY : 1 ≤ Y) (hX : 1 ≤ X) :
    Y⁻¹ * (1+(|t|+Y*X))^(2+2*ε) ≤ Y^(1+2*ε)*(2*height t)^3*X^3 := by
  have hy := zero_lt_one.trans_le hY
  have hh := height_one t
  have hx := zero_lt_one.trans_le hX
  have h₁ : 1+(|t|+Y*X) ≤ Y*(2*height t*X) := by
    have ht := one_le_mul_of_one_le_of_one_le hY hX
    have hv := mul_le_mul_of_nonneg_left ht (height_pos t).le
    rw [← add_assoc]
    change height t + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ Y*X by positivity)]
  have h₂ : (2*height t*X)^(2+2*ε) ≤ (2*height t*X)^3 :=
    (Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hX)
      (by linarith : 2+2*ε ≤ 3)).trans_eq (by norm_num)
  rw [inv_mul_le_iff₀ hy]
  refine (Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ 2+2*ε)).trans ?_
  have hg := height_pos t
  rw [Real.mul_rpow hy.le (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
  rw [show 2+2*ε=1+(1+2*ε) by ring,Real.rpow_add hy,Real.rpow_one,mul_pow]
  ring
def measureCost (ε : ℝ) (H : ℕ → ℝ) (j : ℕ) (T t : ℝ) :=
  H j*((j:ℝ)*width T)^(1+2*ε)*(2*height t)^3
def adjusted (j : ℕ) (x T t v : ℝ) :=
  squares j (direct m₀ x (t+rate T v))
lemma adjusted_nn (j : ℕ) (x T t v : ℝ) : 0 ≤ adjusted m₀ j x T t v := squares_nn _ _
lemma adjusted_cont (hj : 1 ≤ j) (x T t : ℝ) :
    Continuous (adjusted m₀ j x T t) :=
  (squares_cont m₀ hj x).comp (show Continuous (fun v => t+rate T v) by unfold rate;fun_prop)
lemma Costs.adjusted_bound (h : Costs m₀ ε x H) (hε : 0 < ε) (he : ε ≤ 1/2)
    (hj : 1 ≤ j) (t T : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, adjusted m₀ j x T t v) ≤ measureCost ε H j T t * (n:ℝ)^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy := width_pos T
  have hp : 0 < |t|+width T*n := by positivity
  have hb := affine_bound hy (zero_lt_one.trans_le hn') t (squares_cont m₀ hj x)
    (fun _ => squares_nn _ _)
  simp only [adjusted,rate_width]
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left (h.price _ hj _ hp) (inv_nonneg.mpr hy.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (width_step hε he t (width_one T) hn')
    (mul_nonneg (h.nn j) (by positivity))).trans_eq ?_
  rw [measureCost,Real.mul_rpow (by positivity) hy.le]
  ring
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
lemma priced_scale (hε : 0 < ε) (he : ε ≤ 1/2) (hT : 0 < T) :
    fee T^2 * (scale T)^(1+2*ε) ≤ T^(1+2*ε) := by
  rcases le_total T 1 with ht|ht
  · have hh : fee T ≤ T^2 := min_le_right _ _
    rw [scale,max_eq_left ht,Real.one_rpow,mul_one]
    refine (pow_le_pow_left₀ (fee_nn _) hh 2).trans ?_
    rw [← pow_mul,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hT ht (by push_cast;linarith)
  rw [scale,max_eq_right ht]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (fee_nn _) (min_le_left _ _))
lemma priced_width (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j) (hR : 0 < R) :
    fee (R/j)^2 * ((j:ℝ)*width (R/j))^(1+2*ε) ≤ (2*π)^2*R^(1+2*ε) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hp := scale_pos (R/j)
  have hn : (1:ℝ) ≤ 2*π := by linarith [Real.pi_gt_three]
  have hh : (2*π)^(1+2*ε) ≤ (2*π)^2 :=
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith : 1+2*ε ≤ 2)).trans_eq (by norm_num)
  have ht := priced_scale hε he (by positivity : 0 < R/j)
  rw [width,Real.mul_rpow hj'.le (by positivity),Real.mul_rpow (by positivity) hp.le]
  calc
    _ = (2*π)^(1+2*ε) * ((j:ℝ)^(1+2*ε) * (fee (R/j)^2 * scale (R/j)^(1+2*ε))) := by ring
    _ ≤ (2*π)^2*((j:ℝ)^(1+2*ε)*(R/j)^(1+2*ε)) :=
      mul_le_mul hh (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.mul_rpow hj'.le (by positivity),mul_div_cancel₀ _ hj'.ne']
lemma priced_measure (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j) (hR : 0 < R)
    (hH : 0 ≤ H j) (t : ℝ) :
    fee (R/j)^2 * measureCost ε H j (R/j) t ≤
      ((2*π)^2*R^(1+2*ε)) * (H j*(2*height t)^3) := by
  have ht := height_pos t
  unfold measureCost
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (priced_width hε he hj hR) (by positivity))
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Side
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
variable {G₀ : ℕ → ℝ} {h₀ : Mask}
def meter := (2*(8*Real.exp 2)^2)*Real.exp 16
lemma meter_pos : 0 < meter := by unfold meter;positivity
def major (j : ℕ) (T a x t u v : ℝ) :=
  meter * (fee T)^2 *
    (adjusted m₀ j (x+a) T t v + adjusted m₀ j (x-a) T u v)
lemma side_dom (hj : 1 ≤ j) (hh : h₀.Mod j) (hT : 0 < T)
    (ha : |a| ≤ 4) (x t u v : ℝ) :
    ‖side m₀ h₀ j T a x t u v‖ ≤ tail v * major m₀ j T a x t u v := by
  have hm := Mask.control hh hj (direct_sum m₀ (x+a) (t+rate T v))
    (direct_sum m₀ (x-a) (u+rate T v))
  have he : Real.exp (a^2) ≤ Real.exp 16 := Real.exp_le_exp.mpr (by nlinarith [sq_abs a,abs_nonneg a])
  rw [side,norm_mul,norm_mul,factor_norm,tinted]
  have hv := tail_nn v
  refine (mul_le_mul (mul_le_mul (window_price hT v) he (by positivity) (by positivity))
    hm (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold major meter adjusted
  ring
lemma major_integral (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j)
    (h₁ : Costs m₀ ε (x+a) H) (h₂ : Costs m₀ ε (x-a) G₀)
    (t u T : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, major m₀ j T a x t u v) ≤ meter * fee T^2 *
      (measureCost ε H j T t + measureCost ε G₀ j T u)*(n:ℝ)^3 := by
  have hm := meter_pos
  unfold major
  rw [win,integral_const_mul,integral_add (adjusted_cont m₀ hj _ _ _).integrableOn_Icc
    (adjusted_cont m₀ hj _ _ _).integrableOn_Icc,mul_assoc (meter*fee T^2),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (h₁.adjusted_bound m₀ hε he hj t T n hn) (h₂.adjusted_bound m₀ hε he hj u T n hn))
    (by positivity)
def cost := FourierCost*meter*(2*π)^2
lemma cost_pos : 0 < cost := mul_pos (mul_pos FourierCost_pos meter_pos) (by positivity)
lemma side_bound (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j) (hR : 0 < R)
    (hh : h₀.Mod j) (ha : |a| ≤ 4)
    (h₁ : Costs m₀ ε (x+a) H) (h₂ : Costs m₀ ε (x-a) G₀) (t u : ℝ) :
    ‖∫ v : ℝ, side m₀ h₀ j (R/j) a x t u v‖ ≤ cost*R^(1+2*ε)*
      (H j*(2*height t)^3 + G₀ j*(2*height u)^3) := by
  have hm := meter_pos
  have hp := FourierCost_pos
  have hn := h₁.nn j
  have ho := h₂.nn j
  have hwt := width_pos (R/j)
  have hat := height_pos t
  have hau := height_pos u
  have hh₁ : Continuous (major m₀ j (R/j) a x t u) :=
    continuous_const.mul ((adjusted_cont m₀ hj _ _ _).add (adjusted_cont m₀ hj _ _ _))
  have hh₂ (v : ℝ) : 0 ≤ major m₀ j (R/j) a x t u v := mul_nonneg
    (by positivity) (add_nonneg (adjusted_nn _ _ _ _ _ _) (adjusted_nn _ _ _ _ _ _))
  refine (exponential hh₁ hh₂ (by unfold measureCost; positivity)
    (major_integral m₀ hε he hj h₁ h₂ t u (R/j))
    (side_dom m₀ hj hh (by positivity) ha x t u)).trans ?_
  rw [mul_assoc meter, mul_add (fee _ ^ 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (priced_measure hε he hj hR hn t) (priced_measure hε he hj hR ho u)) hm.le) hp.le).trans_eq ?_
  unfold cost
  ring
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
variable {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {S : Finset ℕ} {W : ℕ → Mask}
lemma Costs.partial_le (h : Costs m₀ ε (x+a) H)
    (hh : ∀ J : ℕ, ∑ j ∈ Icc 1 J, H j ≤ C*Real.exp (ε*(x+a)))
    (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C) (ha : |a| ≤ 4)
    (hs : ∀ j ∈ S, 1 ≤ j) :
    ∑ j ∈ S, H j ≤ C*Real.exp (ε*x)*Real.exp 4 := by
  have hl : S ⊆ Icc 1 (S.sup id) := fun j hj => mem_Icc.mpr ⟨hs j hj,le_sup (f:=id) hj⟩
  refine (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => h.nn j)).trans ((hh _).trans ?_)
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hε.le])) hC.le
def pairHeight (t u : ℝ) := (2*height t)^3+(2*height u)^3
lemma pairHeight_pos (t u : ℝ) : 0 < pairHeight t u := by
  have := height_pos t
  have := height_pos u
  unfold pairHeight height
  positivity
def quota (ε C R x t u : ℝ) :=
  cost*R^(1+2*ε)*(C*Real.exp (ε*x)*Real.exp 4)*pairHeight t u
def modeSum (h : Mask) (j : ℕ) (R a x t u : ℝ) :=
  ∫ v : ℝ, side m₀ h j (R/j) a x t u v
lemma modes_le (hc : Costed m₀ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (hx : 4 ≤ x) (ha : |a| ≤ 4) (hs : ∀ j ∈ S, 1 ≤ j)
    (hw : ∀ j ∈ S, (W j).Mod j) (t u : ℝ) :
    ∑ j ∈ S, ‖modeSum m₀ (W j) j R a x t u‖ ≤ quota ε C R x t u := by
  obtain ⟨H,hH,h₁⟩ := hc (x+a) (by linarith [(abs_le.mp ha).1])
  obtain ⟨G,hG,h₂⟩ := hc (x-a) (by linarith [(abs_le.mp ha).2])
  have hl := hH.partial_le m₀ h₁ hε he hC ha hs
  have hr : ∑ j ∈ S, G j ≤ C*Real.exp (ε*x)*Real.exp 4 := by
    simp only [sub_eq_add_neg] at hG h₂
    exact hG.partial_le m₀ h₂ hε he hC (by rwa [abs_neg]) hs
  have hv := sum_le_sum (s:=S) fun j hj => side_bound m₀ hε he (hs j hj) hR (hw j hj) ha hH hG t u
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at hv
  have hc' := cost_pos
  have ht := height_pos t
  have hu := height_pos u
  refine hv.trans ?_
  rw [quota,pairHeight,mul_assoc (cost*_),mul_add (C*_*_)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hl (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))) (by positivity)
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Complement
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ}
variable {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ}
variable {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {S : Finset ℕ} {W : ℕ → Mask}
lemma four (hR : 0 < R) (hj : 1 ≤ j) (h : Mask) (x t u : ℝ) :
    ‖complement m₀ h j (R/j) x t u‖ ≤
      ‖modeSum m₀ h j R 4 x t u‖ + ‖modeSum m₀ h j R (-4) x t u‖ +
      ‖modeSum m₀ h j R 0 x t u‖ + ‖modeSum m₀ h j R 0 x t u‖ := by
  rw [complement_eq m₀ h (by positivity),sideSum]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
lemma finite_complements (hc : Costed m₀ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (hx : 4 ≤ x) (hs : ∀ j ∈ S, 1 ≤ j)
    (hw : ∀ j ∈ S, (W j).Mod j) (t u : ℝ) :
    ∑ j ∈ S, ‖complement m₀ (W j) j (R/j) x t u‖ ≤ 4*quota ε C R x t u := by
  have hh (a : ℝ) (ha : |a| ≤ 4) := modes_le m₀ hc hε he hC hR hx ha hs hw t u
  refine (sum_le_sum (s:=S) (fun j hj => four m₀ hR (hs j hj) (W j) x t u)).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith only [hh 4 (by norm_num),hh (-4) (by norm_num),hh 0 (by norm_num)]
def selected (h : Mask) (b : ℕ) (R x t u : ℝ) (j : ℕ) :=
  if j = 0 then 0 else complement m₀ h (b*j) (R/↑(b*j:ℕ)) x t u
lemma Mask.Mod.mult {b : ℕ} (hh : h₀.Mod b) (hj : b ∣ j) : h₀.Mod j := by
  intro n
  rw [hh n,hh (n % j),Nat.mod_mod_of_dvd _ hj]
lemma selected_series {b : ℕ} (hc : Costed m₀ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (hx : 4 ≤ x) (hb : 0 < b) (hh : h₀.Mod b) (t u : ℝ) :
    Osc.L1 (selected m₀ h₀ b R x t u) (4*quota ε C R x t u) := by
  refine ⟨by simp [selected],fun n => ?_⟩
  let S := (Ioc 0 n).image (fun j => b*j)
  have hs (j) (hj : j ∈ S) : 1 ≤ j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact Nat.mul_pos hb (mem_Ioc.mp hk).1
  have hw (j) (hj : j ∈ S) : h₀.Mod j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact hh.mult (dvd_mul_right _ _)
  have ht := finite_complements m₀ (W:=fun _ => h₀) hc hε he hC hR hx hs hw t u
  unfold S at ht
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb he)] at ht
  exact le_trans (le_of_eq (sum_congr rfl (fun j hj =>
    by rw [selected,ite_eq_right (mem_Ioc.mp hj).1.ne']))) ht
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Modulus
section
namespace GLPrime.Eisen.Quartic.Band
open GLPrime.Smooth GLPrime.Smooth.Smoothed Complex
open scoped ComplexConjugate
noncomputable section
variable (m₀ : Datum) (h₀ : Mask) (b : ℕ)
theorem direct_zero (x t : ℝ) : direct m₀ x t 0 = 0 := by simp [direct]
theorem phase_norm (x t : ℝ) : ‖phase x t‖ = Real.exp (-(x^2)/2) := by
  rw [phase,norm_exp]
  congr 1
  simp [sq]
  ring
theorem direct_up (x t : ℝ) (n : ℕ) : (n:ℝ) * ‖direct m₀ x t n‖ =
    Real.exp (x+1/2) * ‖direct m₀ (x+1) t n‖ := by
  by_cases hn : n = 0
  · simp [hn,direct_zero]
  rw [direct_eq,direct_eq,norm_mul,norm_mul,phase_norm,phase_norm,
    mul_left_comm,mul_left_comm (Real.exp _),← Real.exp_add]
  have h : (n:ℝ) * Real.exp (-((x-Real.log n)^2)/2) =
      Real.exp (x+1/2+-((x+1-Real.log n)^2)/2) := by
    conv => lhs; lhs; rw [← Real.exp_log (by positivity : 0 < (n:ℝ))]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
theorem up_sum (x t : ℝ) : Summable (fun n : ℕ => (n:ℝ)*‖direct m₀ x t n‖) := by
  simp_rw [direct_up]
  exact (direct_sum m₀ _ _).norm.mul_left _
theorem up_tinted (x t : ℝ) : Summable (fun n : ℕ => (n:ℝ)*‖tinted m₀ h₀ x t n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (up_sum m₀ x t)
  rw [tinted,Mask.apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (h₀.bd _)) (by positivity)
def bellReal (x : ℝ) := (x * Real.exp (-x))^2
def kernel (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :=
  if p.1 ≡ p.2 [MOD b*c] then
    (bellReal (((c:ℝ)*R)^2/(p.1*p.2:ℝ)):ℂ) * product (direct m₀ x t) (tinted m₀ h₀ x u) p else 0
def modulus (R x t u : ℝ) (c : ℕ) := ∑' p, kernel m₀ h₀ b R x t u c p
theorem bellReal_nn (x : ℝ) : 0 ≤ bellReal x := sq_nonneg _
theorem bellReal_eq (x : ℝ) : (bellReal x:ℂ) = bell x ^ 2 := by
  simp [bellReal,bell]
theorem bellReal_le {x : ℝ} (hx : 0 ≤ x) : bellReal x ≤ 6/x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,bellReal]
  rw [le_div_iff₀ h,bellReal,mul_pow,← Real.exp_nat_mul]
  have h₀ := Real.pow_div_factorial_le_exp x h.le 3
  norm_num [Nat.factorial] at h₀
  calc
    _ = x^3 * Real.exp (2 * -x) := by push_cast; ring
    _ ≤ (6*Real.exp x) * Real.exp (2 * -x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 6 * Real.exp (-x) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ 6 := mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))
theorem kernel_majorant (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :
    ‖kernel m₀ h₀ b R x t u c p‖ ≤ (6 / R^2 / (c:ℝ)^2) *
      (((p.1:ℝ)*‖direct m₀ x t p.1‖)*((p.2:ℝ)*‖tinted m₀ h₀ x u p.2‖)) := by
  rw [kernel]
  split
  · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (bellReal_nn _),product,
      norm_mul,RCLike.norm_conj]
    apply (mul_le_mul_of_nonneg_right (bellReal_le (by positivity)) (by positivity)).trans_eq
    rw [div_div_eq_mul_div,mul_pow]
    ring
  rw [norm_zero]; positivity
theorem kernel_sum (R x t u : ℝ) :
    Summable (fun p : ℕ × (ℕ × ℕ) => kernel m₀ h₀ b R x t u p.1 p.2) := by
  have hc : Summable (fun c : ℕ => 6 / R^2 / (c:ℝ)^2) := by
    simp_rw [div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  have hs := (up_sum m₀ x t).mul_of_nonneg (up_tinted m₀ h₀ x u) (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  apply Summable.of_norm_bounded (hc.mul_of_nonneg hs (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity))
  rintro ⟨c,m,n⟩
  exact kernel_majorant m₀ h₀ b R x t u c (m,n)
end
end GLPrime.Eisen.Quartic.Band
end

-- Band.Distance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
variable {m n c b : ℕ} (h₀ : Mask)
theorem dist_square (m n : ℕ) : (m.dist n:ℝ)^2 = ((m:ℝ)-n)^2 := by
  rcases le_total m n with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
    ring
  rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
def reducedDist (b m n : ℕ) := if b ∣ m.dist n then m.dist n / b else 0
lemma dist_mem :
    c ∈ (reducedDist b m n).divisors ↔ m ≠ n ∧ m ≡ n [MOD b*c] := by
  rw [Nat.mem_divisors,dist_dvd]
  by_cases he : m = n
  · simp [he,reducedDist]
  have hn : m.dist n ≠ 0 := mt Nat.eq_of_dist_eq_zero he
  rw [and_iff_right he,reducedDist]
  split_ifs with hb
  · have hq : 0 < b := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero hn)
    have hh : 0 < m.dist n / b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hb) hq
    rw [and_iff_left hh.ne',← Nat.mul_dvd_mul_iff_left hq,
      Nat.mul_div_cancel' hb]
  exact iff_of_false (by simp) (fun h => hb ((dvd_mul_right _ _).trans h))
lemma dist_factor (h : c ∈ (reducedDist b m n).divisors) :
    (b*c)*(reducedDist b m n / c) = m.dist n := by
  have hb := (dvd_mul_right _ _).trans (dist_dvd.mp (dist_mem.mp h).2)
  rw [mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h),reducedDist,ite_eq_left hb,
    Nat.mul_div_cancel' hb]
lemma dist_quotient (h : c ∈ (reducedDist b m n).divisors) :
    m ≡ n [MOD b*(reducedDist b m n / c)] := by
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp h
  exact (dist_mem.mp (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn⟩)).2
def off (b : ℕ) (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :=
  if p.1 = p.2 then 0 else kernel m₀ h₀ b R x t u c p
def other (b : ℕ) (R x t u : ℝ) (j : ℕ) (p : ℕ × ℕ) :=
  kernelAt m₀ h₀ (b*j) (R/↑(b*j:ℕ)) x t u p
variable (R x t u : ℝ)
lemma off_zero (h : c ∉ (reducedDist b m n).divisors) :
    off m₀ h₀ b R x t u c (m,n) = 0 := by
  by_cases he : m = n
  · simp [he,off]
  have h₁ : ¬m ≡ n [MOD b*c] := fun hc => h (dist_mem.mpr ⟨he,hc⟩)
  simp [off,kernel,h₁]
lemma other_zero (h : c ∉ (reducedDist b m n).divisors) :
    other m₀ h₀ b R x t u c (m,n) = 0 := by
  by_cases he : m = n
  · rw [he,other,kernelAt_diag]
  have h₁ : ¬m ≡ n [MOD b*c] := fun hc => h (dist_mem.mpr ⟨he,hc⟩)
  simp [other,kernelAt,h₁]
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Switch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
variable (m₀ : Datum)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
variable (h₀ : Mask) {m n c b : ℕ} (R x t u : ℝ)
theorem other_eq (h : c ∈ (reducedDist b m n).divisors) :
    other m₀ h₀ b R x t u c (m,n) = off m₀ h₀ b R x t u (reducedDist b m n/c) (m,n) := by
  obtain ⟨he,h₁⟩ := dist_mem.mp h
  have h₂ := dist_quotient h
  by_cases hm : m = 0
  · simp [other,off,kernelAt,kernel,product,tinted,Mask.apply,hm,direct_zero]
  by_cases hn : n = 0
  · simp [other,off,kernelAt,kernel,product,tinted,Mask.apply,hn,direct_zero]
  have hbc : 0 < (b*c:ℕ) := Nat.pos_of_dvd_of_pos (dist_dvd.mp h₁)
    (Nat.pos_of_ne_zero (mt Nat.eq_of_dist_eq_zero he))
  have ha : (R/↑(b*c:ℕ))^2 * (((m:ℝ)-n)^2/(m*n)) =
      (((reducedDist b m n/c:ℕ):ℝ)*R)^2 / (m*n) := by
    have hF : (m.dist n:ℝ) = ↑(b*c:ℕ) * ↑(reducedDist b m n/c:ℕ) := by
      rw [← Nat.cast_mul,dist_factor h]
    rw [← dist_square,hF]
    field_simp
  rw [other,kernelAt_real m₀ h₀ _ _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
  simp only [off,he,ite_false,kernel,h₁,h₂,ite_true,ha,bellReal_eq]
variable (b : ℕ)
lemma fine_series (j : ℕ) :
    selected m₀ h₀ b R x t u j = ∑' p, other m₀ h₀ b R x t u j p := by
  rw [selected]
  split
  · subst j
    symm
    refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
    rintro ⟨m,n⟩
    apply other_zero
    simp
  rfl
theorem shifted_sum {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) (hf : f 0 = 0)
    (p : ℕ × ℕ) :
    HasSum (fun j => f (other m₀ h₀ b R x t u j p)) (∑' c, f (off m₀ h₀ b R x t u c p)) := by
  obtain ⟨m,n⟩ := p
  let s := (reducedDist b m n).divisors
  have h₁ : ∀ c ∉ s, f (off m₀ h₀ b R x t u c (m,n)) = 0 :=
    fun c hc => (congrArg f (off_zero m₀ h₀ R x t u hc)).trans hf
  rw [tsum_eq_sum h₁,← Nat.sum_div_divisors]
  have h₂ : ∀ j ∉ s, f (other m₀ h₀ b R x t u j (m,n)) = 0 :=
    fun j hj => (congrArg f (other_zero m₀ h₀ R x t u hj)).trans hf
  convert hasSum_sum_of_ne_finset_zero (L:=.unconditional ℕ) h₂ using 1
  exact sum_congr rfl fun j hj => (congrArg f (other_eq m₀ h₀ R x t u hj)).symm
theorem off_sum : Summable (Function.uncurry (off m₀ h₀ b R x t u)) := by
  apply Summable.of_norm_bounded (kernel_sum m₀ h₀ b R x t u).norm
  rintro ⟨c,m,n⟩
  simp only [Function.uncurry_apply_pair,off]
  split
  · rw [norm_zero]; exact norm_nonneg _
  exact le_rfl
theorem other_sum : Summable (Function.uncurry (other m₀ h₀ b R x t u)) := by
  have h := (off_sum m₀ h₀ R x t u b).norm.prod_symm.prod
  have hs := shifted_sum m₀ h₀ R x t u b norm (norm_zero)
  have ht : Summable (fun p : (ℕ × ℕ) × ℕ => ‖other m₀ h₀ b R x t u p.2 p.1‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun p => (hs p).summable,h.congr fun p => (hs p).tsum_eq.symm⟩
  exact ht.prod_symm.of_norm
theorem sum_switch : (∑' c, ∑' p, off m₀ h₀ b R x t u c p) = ∑' j, selected m₀ h₀ b R x t u j := by
  simp_rw [fine_series]
  rw [← (off_sum m₀ h₀ R x t u b).tsum_comm,← (other_sum m₀ h₀ R x t u b).tsum_comm]
  exact tsum_congr fun p => (shifted_sum m₀ h₀ R x t u b id rfl p).tsum_eq.symm
end GLPrime.Eisen.Quartic.Band
end
end

-- Band.Diagonal
section
namespace GLPrime.Eisen.Quartic.Band
open Finset
noncomputable section
variable (m₀ : Datum) (h₀ : Mask) (b : ℕ)
def diagonal (R x t u : ℝ) (c n : ℕ) :=
  (bellReal (((c:ℝ)*R)^2/(n*n:ℝ)):ℂ) * product (direct m₀ x t) (tinted m₀ h₀ x u) (n,n)
variable (R x t u : ℝ)
theorem diagonal_sum : Summable (Function.uncurry (diagonal m₀ h₀ R x t u)) := by
  have hi : Function.Injective (fun p : ℕ × ℕ => (p.1,p.2,p.2)) := by
    rintro ⟨c,m⟩ ⟨d,n⟩ h
    simpa using h
  have h := (kernel_sum m₀ h₀ 1 R x t u).comp_injective hi
  simpa only [Function.comp_def,kernel,Nat.ModEq.refl,ite_true] using! h
theorem kernel_off (c : ℕ) (p : ℕ × ℕ) :
    kernel m₀ h₀ b R x t u c p - off m₀ h₀ b R x t u c p =
      if p.1 = p.2 then diagonal m₀ h₀ R x t u c p.1 else 0 := by
  rcases p with ⟨m,n⟩
  by_cases he : m = n
  · simp [he,off,kernel,diagonal,Nat.ModEq.refl]
  simp [he,off]
theorem modulus_off (c : ℕ) :
    modulus m₀ h₀ b R x t u c - ∑' p, off m₀ h₀ b R x t u c p = ∑' n, diagonal m₀ h₀ R x t u c n := by
  have hs : Summable (kernel m₀ h₀ b R x t u c) := (kernel_sum m₀ h₀ b R x t u).prod_factor c
  have ho : Summable (off m₀ h₀ b R x t u c) := (off_sum m₀ h₀ R x t u b).prod_factor c
  rw [modulus,← hs.tsum_sub ho,(hs.sub ho).tsum_prod]
  simp [kernel_off]
theorem modulus_sum : Summable (modulus m₀ h₀ b R x t u) := (kernel_sum m₀ h₀ b R x t u).prod
theorem split_modulus :
    ∑' c, modulus m₀ h₀ b R x t u c = (∑' n, ∑' c, diagonal m₀ h₀ R x t u c n) + ∑' j, selected m₀ h₀ b R x t u j := by
  rw [← sum_switch,← sub_eq_iff_eq_add,(diagonal_sum m₀ h₀ R x t u).tsum_comm]
  rw [← (modulus_sum m₀ h₀ b R x t u).tsum_sub (show Summable (fun c => ∑' p, off m₀ h₀ b R x t u c p)
    from (off_sum m₀ h₀ R x t u b).prod)]
  exact tsum_congr (modulus_off m₀ h₀ b R x t u)
end
end GLPrime.Eisen.Quartic.Band
end

-- Band.Riemann
section
namespace GLPrime.Eisen.Quartic.Band
open MeasureTheory Set
noncomputable section
def envelope (A s : ℝ) := (1 + A*s^2) * Real.exp (-2*s)
def top (A z : ℝ) := envelope A (z^2)
def weight (z : ℝ) := bellReal (z^2)
def area := ∫ z in Ioi (0:ℝ), weight z
variable {A d : ℝ}
theorem envelope_anti (h₀ : 0 ≤ A) (h₁ : A ≤ 1) : Antitone (envelope A) := by
  apply antitone_of_deriv_nonpos (by unfold envelope; fun_prop)
  intro s
  have hd := ((((hasDerivAt_id' s).pow 2).const_mul A).const_add 1).mul
    (((hasDerivAt_id' s).const_mul (-2)).exp)
  unfold envelope
  erw [hd.deriv]
  simp only [Pi.pow_apply]
  have h : A * (s-s^2) ≤ 1 := by
    nlinarith [mul_nonneg h₀ (sq_nonneg (s-1/2))]
  convert mul_nonpos_of_nonpos_of_nonneg (show 2 * (A*(s-s^2) - 1) ≤ 0 by linarith)
      (Real.exp_pos (-2*s)).le using 1
  push_cast
  ring
theorem top_nn (h₀ : 0 ≤ A) (z : ℝ) : 0 ≤ top A z := by
  unfold top envelope; positivity
theorem top_majorant (h₁ : A ≤ 1) (z : ℝ) : top A z ≤ 3 * Real.exp (-1 * z^2) := by
  have h := Real.pow_div_factorial_le_exp _ (sq_nonneg z) 2
  norm_num [Nat.factorial] at h
  have hs : 1 + A*(z^2)^2 ≤ 3 * Real.exp (z^2) := by
    nlinarith [Real.one_le_exp (sq_nonneg z),mul_le_mul_of_nonneg_right h₁ (sq_nonneg (z^2))]
  unfold top envelope
  apply (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring
theorem top_int (h₀ : 0 ≤ A) (h₁ : A ≤ 1) : Integrable (top A) := by
  have hc : Continuous (top A) := by unfold top envelope; fun_prop
  apply ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (3:ℝ)).mono' hc.aestronglyMeasurable
  exact .of_forall fun z => by rw [Real.norm_of_nonneg (top_nn h₀ _)]; exact top_majorant h₁ z
theorem top_compare (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (hd : 0 < d) :
    Summable (fun n : ℕ => top A (d*n)) ∧
      (∑' n : ℕ, top A (d*n)) ∈
        Icc (d⁻¹ * ∫ z in Ioi (0:ℝ), top A z) (1+d⁻¹ * ∫ z in Ioi (0:ℝ), top A z) := by
  have ha : AntitoneOn (fun z : ℝ => top A (d*z)) (Ici 0) := by
    intro s hs t _ hst
    have : 0 ≤ s := hs
    apply envelope_anti h₀ h₁
    gcongr
  have hi := (integrableOn_Ioi_comp_mul_left_iff (top A) 0 hd).mpr
    (top_int h₀ h₁).integrableOn
  have hp : ∀ z ∈ Ioi 0, 0 ≤ top A (d*z) := fun z _ => top_nn h₀ _
  have hs := ha.summable_of_integrableOn_Ioi_zero hi hp
  have hl := ha.integral_le_tsum hs hp
  have hu := ha.tsum_le_integral hi hp
  rw [integral_comp_mul_left_Ioi _ _ hd,mul_zero,smul_eq_mul] at hl hu
  rw [show top A 0 = 1 by simp [top,envelope]] at hu
  exact ⟨hs,hl,hu⟩
theorem weight_sub (z : ℝ) : weight z = top 1 z - top 0 z := by
  unfold weight bellReal top envelope
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)* -(z^2) = -2*z^2 by ring]
  ring
theorem weight_int : Integrable weight := by
  rw [show weight = (fun z => top 1 z - top 0 z) by ext z; exact weight_sub z]
  exact (top_int zero_le_one le_rfl).sub (top_int le_rfl zero_le_one)
theorem area_pos : 0 < area := by
  have he : Function.support weight ∩ Ioi (0:ℝ) = Ioi (0:ℝ) := by
    refine inter_eq_self_of_subset_right fun z hz => ?_
    have : 0 < z := hz
    exact (show 0 < weight z by unfold weight bellReal; positivity).ne'
  rw [area,setIntegral_pos_iff_support_of_nonneg_ae (f:=weight) (.of_forall fun z => bellReal_nn _)
    weight_int.integrableOn,he,Real.volume_Ioi]
  exact ENNReal.zero_lt_top
theorem weight_compare (hd : 0 < d) :
    Summable (fun n : ℕ => weight (d*n)) ∧ |(∑' n : ℕ, weight (d*n)) - d⁻¹*area| ≤ 1 := by
  obtain ⟨hs,h₁,h₂⟩ := top_compare zero_le_one le_rfl hd
  obtain ⟨hs',h₃,h₄⟩ := top_compare le_rfl zero_le_one hd
  simp_rw [weight_sub,area,weight_sub]
  rw [hs.tsum_sub hs',integral_sub (top_int zero_le_one le_rfl).integrableOn
    (top_int le_rfl zero_le_one).integrableOn,mul_sub]
  exact ⟨hs.sub hs',abs_le.mpr ⟨by linarith,by linarith⟩⟩
end
end GLPrime.Eisen.Quartic.Band
end

-- Band.Simple
section
namespace GLPrime.Eisen.Quartic.Band
open Complex Finset Filter
open scoped Classical Topology
noncomputable section
def decay (α : ℝ) (n : ℕ) := (n:ℝ)^(-1-α)
def decayCost (α : ℝ) := ∑' n, decay α n
theorem decay_nn (α : ℝ) (n : ℕ) : 0 ≤ decay α n := by unfold decay; positivity
theorem decayCost_nn (α : ℝ) : 0 ≤ decayCost α := tsum_nonneg (decay_nn _)
theorem decay_sum {α : ℝ} (ha : 0 < α) : Summable (decay α) :=
  Real.summable_nat_rpow.mpr (by linarith)
end
end GLPrime.Eisen.Quartic.Band
namespace GLPrime.Eisen.Quartic.Band
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped ComplexConjugate
noncomputable section
variable (m₀ : Datum) (h₀ : Mask)
def pair (x t u : ℝ) (n : ℕ) := product (direct m₀ x t) (tinted m₀ h₀ x u) (n,n)
def moment (x t u : ℝ) := ∑' n : ℕ, (n:ℂ)*pair m₀ h₀ x t u n
theorem pair_norm (x t u : ℝ) (n : ℕ) :
    ‖pair m₀ h₀ x t u n‖ = ‖direct m₀ x t n‖ * ‖tinted m₀ h₀ x u n‖ := by
  rw [pair,product,norm_mul,RCLike.norm_conj]
theorem moment_sum (x t u : ℝ) : Summable (fun n : ℕ => (n:ℂ)*pair m₀ h₀ x t u n) := by
  apply Summable.of_norm
  simp_rw [norm_mul,norm_natCast,pair_norm,← mul_assoc]
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun _ _ h => (Prod.mk.inj h).1
  have H := ((up_sum m₀ x t).mul_of_nonneg (tinted_sum m₀ h₀ x u).norm
    (fun n => by dsimp; positivity) (fun n => norm_nonneg _)).comp_injective
    hi
  simpa only [Function.comp_def] using H
variable {ε : ℝ}
theorem constant_price (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖constant m₀ n‖ ≤ C * Real.exp ((ε-1/2)*Real.log n) := by
  obtain ⟨D,hD,hf⟩ := div_price (by positivity : 0 < ε/2)
  refine ⟨D^2*‖(mass:ℂ)‖,by positivity,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by positivity
  rw [constant,norm_mul,norm_mul,norm_raw hn]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((coeff_bound m₀ n).trans (pow_le_pow_left₀ (tauD_nn _) (hf n) 2))
    (by positivity)) (by positivity)).trans_eq
  rw [mul_pow,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_nat_mul,
    mul_assoc (D^2),← Real.exp_add]
  push_cast
  rw [show 2*(Real.log n * (ε/2)) + Real.log n * (-(1/2)) = (ε-1/2)*Real.log n by ring]
  ring
theorem direct_price (hε : 0 < ε) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, ∀ n : ℕ, 0 < n →
      ‖direct m₀ x t n‖ ≤ C * Real.exp (σ*x) * (n:ℝ)^(ε-1/2-σ) := by
  obtain ⟨D,hD,h⟩ := constant_price m₀ hε
  refine ⟨D*Real.exp (σ^2/2),by positivity,fun x t n hn => ?_⟩
  rw [direct_eq,norm_mul,phase_norm]
  apply (mul_le_mul_of_nonneg_right (h n hn) (by positivity)).trans
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  simp only [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [Real.exp_le_exp]
  linarith [sq_nonneg (x-Real.log n+σ)]
theorem pair_price (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h₀ : Mask) (x t u : ℝ),
      Summable (pair m₀ h₀ x t u) ∧ ∑' n, ‖pair m₀ h₀ x t u n‖ ≤ C * (Real.exp x)^ε := by
  obtain ⟨D,hD,h⟩ := direct_price m₀ (by positivity : 0 < ε/4) (ε/2)
  refine ⟨D^2 * decayCost (ε/2),mul_nonneg (sq_nonneg _) (decayCost_nn _),
    fun h₀ x t u => ?_⟩
  have hm (n : ℕ) : ‖pair m₀ h₀ x t u n‖ ≤ D^2 * (Real.exp x)^ε * decay (ε/2) n := by
    rw [pair_norm]
    rcases Nat.eq_zero_or_pos n with h₀|hn
    · rw [h₀,direct_zero,norm_zero,zero_mul]
      exact mul_nonneg (by positivity) (decay_nn _ _)
    have hp : 0 < (n:ℝ) := by positivity
    have hu : ‖tinted m₀ h₀ x u n‖ ≤ ‖direct m₀ x u n‖ := by
      rw [tinted,Mask.apply,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h₀.bd _)
    apply (mul_le_mul (h x t n hn) (hu.trans (h x u n hn)) (norm_nonneg _) (by positivity)).trans_eq
    rw [← sq,mul_pow,mul_pow,← Real.exp_nat_mul,← Real.rpow_mul_natCast hp.le,
      Real.rpow_def_of_pos (Real.exp_pos x),Real.log_exp,decay]
    push_cast
    rw [show 2*(ε/2*x) = x*ε by ring,show (ε/4-1/2-ε/2)*2 = -1-ε/2 by ring]
  have hs := (decay_sum (by positivity : 0 < ε/2)).mul_left (D^2*(Real.exp x)^ε)
  have hs' := Summable.of_norm_bounded hs hm
  refine ⟨hs',(hs'.norm.tsum_le_tsum hm hs).trans_eq ?_⟩
  rw [tsum_mul_left,decayCost]
  ring
end
end GLPrime.Eisen.Quartic.Band
end

-- Rise.Direct
section
namespace GLPrime.Eisen.Quartic.Rise
open Finset Complex Sieve Band GLPrime.Smooth GLPrime.Smooth.Smoothed
noncomputable section
variable (Ξ : Rig)
def front (x t : ℝ) (n : ℕ) := Ξ.β n * direct Ξ.form x t n
lemma front_sum (x t : ℝ) : Summable (front Ξ x t) :=
  marked_sum Ξ.β (direct_sum Ξ.form x t)
lemma front_zero (x t : ℝ) : front Ξ x t 0 = 0 := by simp [front,direct_zero]
theorem direct_square (x t : ℝ) (n : ℕ) :
    ‖front Ξ x t n‖^2 = sqMass Ξ n * mass^2 * Real.exp (-(x-Real.log n)^2) := by
  rw [front,direct_eq,Band.constant,← mul_assoc,← mul_assoc,← mul_assoc]
  rw [norm_mul,norm_mul,phase_norm,norm_real,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,← Real.exp_nat_mul]
  push_cast
  rw [show 2*(-(x-Real.log n)^2/2) = -(x-Real.log n)^2 by ring]
  rfl
variable {δ ε x : ℝ}
theorem weighted_direct (x δ : ℝ) (n : ℕ) :
    Real.exp (δ*x) * ‖front Ξ x 0 n‖^2 ≤ mass^2 * Real.exp (δ^2/4) * paid Ξ δ n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [front_zero,paid_zero]
  rw [direct_square,paid,Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  have he : Real.exp (δ*x) * Real.exp (-(x-Real.log n)^2) ≤
      Real.exp (δ^2/4) * Real.exp (Real.log n*δ) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [sq_nonneg (x-Real.log n-δ/2)]
  apply le_trans (b := sqMass Ξ n * mass^2 * (Real.exp (δ^2/4) * Real.exp (Real.log n*δ)))
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg (sqMass_nn Ξ n) (sq_nonneg _))
  exact le_of_eq (by ring)
variable {Ξ : Rig}
theorem Sparse.initial (h : Sparse Ξ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ N : ℕ,
      ∑ n ∈ range N, ‖front Ξ x 0 n‖^2 ≤ C * Real.exp (-δ*x) := by
  have hm : 0 ≤ ∑' n, paid Ξ δ n := tsum_nonneg (paid_nn Ξ δ)
  refine ⟨mass^2 * Real.exp (δ^2/4) * ∑' n, paid Ξ δ n,by positivity,fun x N => ?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _),mul_sum]
  apply (sum_le_sum (fun n _ => weighted_direct Ξ x δ n)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((show Summable _ from h).sum_le_tsum _ (fun _ _ => paid_nn Ξ δ _))
    (by positivity)
theorem truncate_point (he : 0 < ε) (hx : 0 ≤ x) {n : ℕ}
    (hn : Real.exp ((1+ε)*x) ≤ n) :
    Real.exp ((2+2/ε)*x) * (n:ℝ)^(-(2+2/ε)) ≤
      Real.exp (-x/2) * decay (1/2) n := by
  have hp := (Real.exp_pos _).trans_le hn
  have ha := Real.le_log_iff_exp_le hp |>.mpr hn
  rw [decay,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ha he.le,mul_nonneg he.le hx]
theorem saved_truncate (Ξ : Rig) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ N : ℕ, Real.exp ((1+ε)*x) ≤ N →
      ∑' n : ℕ, ‖front Ξ x 0 (n+N)‖ ≤ C * Real.exp (-x/2) := by
  obtain ⟨D,hD,h⟩ := direct_price Ξ.form (by norm_num : (0:ℝ) < 1/2) (2+2/ε)
  have h₀ : 0 < (1/2:ℝ) := by norm_num
  refine ⟨D * decayCost (1/2),mul_nonneg hD (decayCost_nn _),fun x hx N hN => ?_⟩
  let b := D * Real.exp (-x/2)
  have hb (n : ℕ) : ‖front Ξ x 0 (n+N)‖ ≤ b * decay (1/2) (n+N) := by
    have hn := hN.trans (Nat.cast_le.mpr (Nat.le_add_left N n))
    have hp := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hn)
    rw [front,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Ξ.β.norm_le_one _)).trans
    apply (h x 0 _ hp).trans
    rw [sub_self,zero_sub,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (truncate_point he hx hn) hD).trans_eq
    unfold b; ring
  have hs := (decay_sum h₀).mul_left b
  apply (((summable_nat_add_iff N).mpr (front_sum Ξ x 0).norm).tsum_le_tsum hb
    ((summable_nat_add_iff N).mpr hs)).trans
  apply (tsum_comp_le_tsum_of_inj hs (fun n => mul_nonneg
    (by unfold b; positivity) (decay_nn _ _))
      (show Function.Injective (fun n : ℕ => n+N) from fun _ _ h => Nat.add_right_cancel h)).trans_eq
  rw [tsum_mul_left]
  unfold b decayCost
  ring
end
end GLPrime.Eisen.Quartic.Rise
namespace GLPrime.Eisen.Quartic.Rise
open Finset Sieve
noncomputable section
variable {Ξ : Rig} {δ : ℝ}
theorem Sparse.sieve (h : Sparse Ξ δ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ Y : ℕ, (Y:ℝ)^2 ≤ Real.exp x →
      (∑ q ∈ Icc 1 Y, Sieve.energy q (front Ξ x 0)) ≤ C * Real.exp ((1-19*δ/20)*x) := by
  obtain ⟨A,ha,hA⟩ := h.initial
  obtain ⟨B,hb,hB⟩ := saved_truncate Ξ (by positivity : 0 < δ/20)
  refine ⟨6*A+2*B^2,by positivity,fun x hx Y hY => ?_⟩
  rcases Nat.eq_zero_or_pos Y with rfl|hy
  · rw [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),sum_empty]
    positivity
  let U := Real.exp ((1+δ/20)*x)
  let N := ⌈U⌉₊
  have hu : Real.exp x ≤ U := Real.exp_le_exp.mpr (by nlinarith)
  have hu' := (Real.one_le_exp hx).trans hu
  have hn : (N:ℝ)+Y^2 ≤ 3*U := by
    have hn' : (N:ℝ) < U+1 := Nat.ceil_lt_add_one (zero_le_one.trans hu')
    linarith
  apply (energy_sum Y hy (front_sum Ξ x 0) (hB x hx N (Nat.le_ceil _))).trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
      (hA x N) (sum_nonneg (fun _ _ => by positivity)) (by unfold U; positivity)).trans_eq
    rw [show 2*(3*U)*(A*Real.exp (-δ*x)) = 6*A*(U*Real.exp (-δ*x)) by ring]
    unfold U
    rw [← Real.exp_add,show (1+δ/20)*x+-δ*x = (1-19*δ/20)*x by ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg _)).trans
  rw [mul_pow,← Real.exp_nat_mul,show 2*Real.exp x*(B^2*Real.exp ((↑(2:ℕ):ℝ)*(-x/2))) =
      2*B^2 * (Real.exp x * Real.exp ((↑(2:ℕ):ℝ)*(-x/2))) by ring,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  nlinarith
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Odd
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
def shortSet (q : ℕ) := Icc 1 ((q-1)/2)
def odds (q : ℕ) [NeZero q] := univ.filter (fun χ : DirichletCharacter ℂ q => ¬χ.Even)
variable {q i j : ℕ} [NeZero q]
theorem mem_short : i ∈ shortSet q ↔ 0 < i ∧ 2*i < q := by
  have := NeZero.pos q
  rw [shortSet,mem_Icc]; omega
theorem odd_sym {χ : DirichletCharacter ℂ q} (hh : χ ∈ odds q) : ¬χ.Even := by
  exact (mem_filter.mp hh).2
theorem odd_primitive (hq : q.Prime) {χ : DirichletCharacter ℂ q} (hh : χ ∈ odds q) :
    χ.IsPrimitive := by
  rcases (Nat.dvd_prime hq).mp χ.conductor_dvd_level with he|he
  · have h₁ : χ = 1 := eq_one_iff_conductor_eq_one.mpr he
    exact (odd_sym hh (by rw [h₁]; exact even_one)).elim
  exact he
theorem odd_orthogonal (hq : q.Prime) (hi : i ∈ shortSet q) (hj : j ∈ shortSet q) :
    (∑ χ ∈ odds q, conj (χ i) * χ j) = if i = j then (q.totient:ℂ)/2 else 0 := by
  obtain ⟨hi',hi''⟩ := mem_short.mp hi
  obtain ⟨hj',hj''⟩ := mem_short.mp hj
  have hc : i.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hi' h).not_gt (by omega))).symm
  have he : i ≡ j [MOD q] ↔ i = j :=
    ⟨fun h => h.eq_of_lt_of_lt (by omega) (by omega),fun h => h ▸ Nat.ModEq.refl _⟩
  have hn : ¬i ≡ q-j [MOD q] := by
    intro h
    have : i = q-j := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  rw [odds,sum_filter]
  trans ((∑ χ : DirichletCharacter ℂ q, conj (χ i) * χ j) -
    (∑ χ : DirichletCharacter ℂ q, conj (χ i) * χ ↑(q-j:ℕ)))/2
  · rw [← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun χ _ => ?_
    rw [Nat.cast_sub (by omega : j ≤ q),ZMod.natCast_self,zero_sub,
      show -(j:ZMod q) = -1 * (j:ZMod q) by ring,map_mul]
    rcases χ.even_or_odd with h|h
    · rw [ite_eq_right (not_not.mpr h),show χ (-1) = 1 from h];ring
    rw [ite_eq_left h.not_even,show χ (-1) = -1 from h];ring
  rw [orthogonal,orthogonal]
  simp only [eq_true hc,he,hn,true_and,ite_false,sub_zero,ite_div,zero_div]
theorem odd_square (hq : q.Prime) (b : ℕ → ℂ) :
    (∑ χ ∈ odds q, ‖∑ n ∈ shortSet q, χ n * b n‖^2) =
      (q.totient:ℝ)/2 * ∑ n ∈ shortSet q, ‖b n‖^2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_pow,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_natCast]
  have he (χ : DirichletCharacter ℂ q) :
      (‖∑ n ∈ shortSet q, χ n * b n‖:ℂ)^2 =
      ∑ i ∈ shortSet q, ∑ j ∈ shortSet q, (conj (χ i) * χ j) * (conj (b i) * b j) := by
    rw [← conj_mul',map_sum,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [map_mul]; ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  rw [sum_eq_single_of_mem i hi]
  · rw [← sum_mul,odd_orthogonal hq hi hi,ite_eq_left rfl,conj_mul']
  intro j hj hh
  rw [← sum_mul,odd_orthogonal hq hi hj,ite_eq_right (Ne.symm hh),zero_mul]
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Switch
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset Sieve DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Classical ComplexConjugate
noncomputable section
open General (combine combine_nat)
open Adjoint (conductor parity)
variable (Ξ : Rig)
def side := decide (Ξ.β (-1) * (-1) = 1)
def arch := Adjoint.params Ξ.form.k (side Ξ)
def shifted (x : ℝ) := conductor Ξ.B + x
def reflected (x : ℝ) (n : ℕ) :=
  Ξ.β⁻¹ n * Delta.dualAt Ξ.form.k Ξ.form.c (shifted Ξ x) 0 (side Ξ) n
def longPart (q : ℕ) (x : ℝ) (n : ℕ) := if n ∈ shortSet q then 0 else reflected Ξ x n
theorem reflected_sum (x : ℝ) : Summable (reflected Ξ x) :=
  marked_sum _ (Delta.dualAt_sum _ _ Ξ.form.form _ _ _)
theorem long_sum (q : ℕ) (x : ℝ) : Summable (longPart Ξ q x) := by
  apply Summable.of_norm_bounded (reflected_sum Ξ x).norm
  intro n
  rw [longPart]; split
  · exact norm_zero.trans_le (norm_nonneg _)
  exact le_rfl
variable {q : ℕ} [NeZero q]
theorem inverse_odd {χ : DirichletCharacter ℂ q} (hh : χ ∈ odds q) :
    ¬ (χ⁻¹).Even := by
  intro he
  have hv : (χ⁻¹) (-1) = 1 := he
  rw [← Rankin.char_conj] at hv
  exact odd_sym hh (by simpa [DirichletCharacter.Even] using congrArg (starRingEnd ℂ) hv)
lemma combine_side {χ : DirichletCharacter ℂ q} (hh : χ ∈ odds q) :
    parity (combine (Ξ.β,χ⁻¹)) = side Ξ := by
  have hu : (χ⁻¹).Odd := (χ⁻¹).even_or_odd.resolve_left (inverse_odd hh)
  unfold parity DirichletCharacter.Even side
  have ht : combine (Ξ.β,χ⁻¹) (-1) = Ξ.β (-1) * (-1) := by
    rw [General.combine_unit _ _ (IsUnit.neg isUnit_one)]
    simp only [map_neg,map_one,show χ⁻¹ (-1) = -1 from hu]
  simp only [ht]
lemma odd_dual (hq : q.Prime) (hl : Ξ.B < q) {χ : DirichletCharacter ℂ q}
    (hh : χ ∈ odds q) (x : ℝ) :
    ‖spectrum q χ⁻¹ (front Ξ x 0)‖ = ‖spectrum q χ (reflected Ξ (3*Real.log q-x))‖ := by
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Ξ.pos hl)).symm
  have hp := Climb.rigid_product hc Ξ.prim (odd_primitive hq hh).inv
  have hd : 16 ∣ Ξ.B*q := dvd_mul_of_dvd_left Ξ.large _
  have ht : 1 < Ξ.B*q := hq.one_lt.trans_le (Nat.le_mul_of_pos_left _ Ξ.pos)
  let _ : Fact (1 < Ξ.B*q) := ⟨ht⟩
  have h₂ : Ξ.form.L^2 ∣ Ξ.B*q := dvd_mul_of_dvd_left Ξ.level _
  have h₁ := (dvd_pow_self Ξ.form.L (by decide : 2 ≠ 0)).trans h₂
  have he := Adjoint.smoothed (combine (Ξ.β,χ⁻¹)) _ _ Ξ.form.form h₁ h₂ hp
    (Delta.nonquad hp hd) x 0
  have hi : (combine (Ξ.β,χ⁻¹))⁻¹ = combine (Ξ.β⁻¹,χ) := by simp [combine,mul_comm]
  have hv := congrArg norm he
  have hu : conductor (Ξ.B*q)-x = shifted Ξ (3*Real.log q-x) := by
    have hB := Ξ.pos
    have hq₀ := hq.pos
    rw [shifted,Adjoint.conductor,Adjoint.conductor,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    ring
  rw [norm_mul,Zag.norm_omega _ _ _ hp,one_mul,neg_zero,hi,combine_side Ξ hh,hu] at hv
  refine Eq.trans ?_ (hv.trans ?_)
  · unfold spectrum sumAt
    apply congrArg norm
    refine tsum_congr fun n => ?_
    simp only [Adjoint.mark,combine_nat,front,direct,coeff_eq]
    ring
  unfold spectrum sumAt
  apply congrArg norm
  refine tsum_congr fun n => ?_
  simp only [Adjoint.mark,combine_nat,reflected,Delta.dualAt,Delta.terms]
  ring
theorem odd_energy (hq : q.Prime) (hl : Ξ.B < q) (x : ℝ) :
    (∑ χ ∈ odds q, ‖spectrum q χ (reflected Ξ (3*Real.log q-x))‖^2) ≤
      Sieve.energy q (front Ξ x 0) := by
  rw [Sieve.energy_eq]
  apply sum_le_sum_of_injOn (fun χ => χ⁻¹) (Equiv.inv _).injective.injOn
  · intro χ hh
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_univ _,(odd_primitive hq hψ).inv⟩
  · intro χ hh
    rw [odd_dual Ξ hq hl hh]
  exact fun _ _ _ => sq_nonneg _
omit [NeZero q] in
theorem short_eq (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ n ∈ shortSet q, χ n * reflected Ξ x n) =
      spectrum q χ (reflected Ξ x) - spectrum q χ (longPart Ξ q x) := by
  have hs (f : ℕ → ℂ) (hf : Summable f) : Summable (fun n : ℕ => χ n * f n) := by
    apply Summable.of_norm_bounded hf.norm
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [spectrum,spectrum,← (hs _ (reflected_sum Ξ x)).tsum_sub (hs _ (long_sum Ξ q x))]
  symm
  rw [tsum_eq_sum (s:=shortSet q)]
  · exact sum_congr rfl fun _ hn => by rw [longPart,ite_eq_left hn,mul_zero,sub_zero]
  exact fun _ hn => by rw [longPart,ite_eq_right hn,sub_self]
def longEnergy (q : ℕ) [NeZero q] (x : ℝ) :=
  ∑ χ : DirichletCharacter ℂ q, ‖spectrum q χ (longPart Ξ q x)‖^2
theorem short_bound (hq : q.Prime) (hl : Ξ.B < q) (x : ℝ) :
    (q.totient:ℝ)/2 * (∑ n ∈ shortSet q, ‖reflected Ξ (3*Real.log q-x) n‖^2) ≤
      2 * Sieve.energy q (front Ξ x 0) + 2 * longEnergy Ξ q (3*Real.log q-x) := by
  rw [← odd_square hq]
  simp_rw [short_eq]
  have hl' (y : ℝ) : (∑ χ ∈ odds q, ‖spectrum q χ (longPart Ξ q y)‖^2) ≤ longEnergy Ξ q y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (odd_energy Ξ hq hl x) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hl' _) (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro χ _
  have he (a b : ℂ) : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  exact he _ _
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Window
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped Real FourierTransform Topology
noncomputable section
variable (Ξ : Rig)
def oddKernel (x : ℝ) := kernel (transform (arch Ξ)) x 0
def oddPacket (u : ℝ) := Smoothed.packet (transform (arch Ξ)) 0 0 (line 0 u)
theorem odd_fourier (u : ℝ) : 𝓕 (oddPacket Ξ) u = oddKernel Ξ (-2*π*u) := by
  rw [Real.fourier_eq',oddKernel,kernel,verticalInt]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,smul_eq_mul,oddPacket,Smoothed.packet,Smoothed.packet,Smoothed.bump,
    Smoothed.bump,← mul_assoc,← exp_add]
  congr 2
  unfold line
  push_cast
  ring
theorem odd_seen : ∃ y : ℝ, oddKernel Ξ y ≠ 0 := by
  by_contra! h
  have hf : 𝓕 (oddPacket Ξ) = 0 := funext (fun u => (odd_fourier Ξ u).trans (h _))
  have hh : Strip (transform (arch Ξ)) := strip_transform _ (Adjoint.params_bound Ξ.form.k (side Ξ))
  have hc : Continuous (oddPacket Ξ) := continuous_iff_continuousAt.mpr fun u =>
    (hh.packet_diff 0 0 (z := line 0 u) (by simp)).continuousAt.comp (line_cont 0).continuousAt
  have hi : Integrable (oddPacket Ξ) := hh.integrable 0 0 (by simp)
  have hi' : Integrable (𝓕 (oddPacket Ξ)) := by rw [hf]; exact integrable_zero _ _ _
  have he := congrFun (hc.fourierInv_fourier_eq hi hi') 0
  have hn := Edge.factor_ne (arch Ξ) (s:=(2:ℂ)⁻¹) (by simp)
  rw [hf,Real.fourierInv_eq'] at he
  simp [oddPacket,Smoothed.packet,Smoothed.bump,line,transform,mul_inv_cancel₀ hn] at he
theorem odd_cont : Continuous (oddKernel Ξ) := by
  refine LipschitzWith.continuous (K:=⟨momentCost 1,momentCost_nn 1⟩) ?_
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  change ‖oddKernel Ξ x - oddKernel Ξ y‖ ≤ momentCost 1 * ‖x-y‖
  simpa [Real.norm_eq_abs,mul_comm,oddKernel,arch] using GLPrime.Smooth.Dual.kernel_change _ (Adjoint.params_bound Ξ.form.k (side Ξ)) x y 0
theorem odd_window_base : ∃ y d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ z : ℝ,
    y-4*d ≤ z → z ≤ y → c ≤ ‖oddKernel Ξ z‖^2 := by
  obtain ⟨y,hy⟩ := odd_seen Ξ
  have hp : 0 < ‖oddKernel Ξ y‖^2 := by positivity
  have he : ∀ᶠ z in 𝓝 y, ‖oddKernel Ξ y‖^2/2 < ‖oddKernel Ξ z‖^2 :=
    ((odd_cont Ξ).norm.pow 2).continuousAt.eventually (lt_mem_nhds (by simp only [Pi.pow_apply]; linarith))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨y,r/5,‖oddKernel Ξ y‖^2/2,by positivity,by positivity,?_⟩
  intro z hz hz'
  apply (hh (y:=z) _).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
theorem odd_window : ∃ y d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ z : ℝ,
    y-4*d ≤ z → z ≤ y → c ≤ ‖oddKernel Ξ (shifted Ξ z)‖^2 := by
  obtain ⟨y,d,c,hd,hc,hh⟩ := odd_window_base Ξ
  exact ⟨y-Adjoint.conductor Ξ.B,d,c,hd,hc,fun z hz hz' => hh _
    (by unfold shifted; linarith) (by unfold shifted; linarith)⟩
end
end GLPrime.Eisen.Quartic.Rise
end

-- Rise.Classes
section
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset
open scoped ComplexConjugate
noncomputable section
variable (q : ℕ) [NeZero q]
def row (b : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i.Coprime q ∧ i ≡ j [MOD q] then conj (b i)*b j else 0
omit [NeZero q] in
theorem row_bound (b : ℕ → ℂ) (i j : ℕ) :
    (row q b i j).re ≤ if i ≡ j [MOD q] then ‖b i‖ * ‖b j‖ else 0 := by
  by_cases h : i ≡ j [MOD q]
  · rw [ite_eq_left h]
    apply (re_le_norm _).trans
    rw [row]
    split
    · rw [norm_mul,RCLike.norm_conj]
    rw [norm_zero]; positivity
  simp [row,h]
theorem orthogonal_square (S : Finset ℕ) (b : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, χ n * b n‖^2) =
      q.totient * ∑ i ∈ S, ∑ j ∈ S, (row q b i j).re := by
  have h (χ : DirichletCharacter ℂ q) :
      (‖∑ n ∈ S, χ n * b n‖:ℂ)^2 =
      ∑ i ∈ S, ∑ j ∈ S, (conj (χ i) * χ j) * (conj (b i) * b j) := by
    rw [← conj_mul',map_sum,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [map_mul]; ring
  have e : (∑ χ : DirichletCharacter ℂ q, (‖∑ n ∈ S, χ n * b n‖:ℂ)^2) =
      (q.totient:ℂ) * ∑ i ∈ S, ∑ j ∈ S, row q b i j := by
    simp_rw [h]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← sum_mul,orthogonal,row]
    split <;> simp
  have he := congrArg re e
  simpa only [re_sum,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,
    ← ofReal_pow,ofReal_re] using he
end
end GLPrime.Eisen.Quartic.Rise
namespace GLPrime.Eisen.Quartic.Rise
open Complex Finset Filter
open scoped Classical
noncomputable section
structure ClassBound (q : ℕ) (b : ℕ → ℂ) (p k : ℕ → ℝ) (A D : ℝ) : Prop where
  series : Summable b
  total : Summable p
  nn : ∀ n, 0 ≤ p n
  kn : ∀ n, 0 ≤ k n
  bound : 0 ≤ A
  uniform : 0 ≤ D
  single : ∀ n, ‖b n‖^2 ≤ A * p n * k n
  classSum : ∀ S : Finset ℕ, ∀ i : ℕ, ∑ j ∈ S with i ≡ j [MOD q], k j ≤ D
variable {q : ℕ} {b : ℕ → ℂ} {p k : ℕ → ℝ} {A D : ℝ}
def charge (q : ℕ) (p k : ℕ → ℝ) (i j : ℕ) :=
  if i ≡ j [MOD q] then p i * k j else 0
theorem ClassBound.cross (h : ClassBound q b p k A D) (i j : ℕ) :
    (row q b i j).re ≤ A * (charge q p k i j + charge q p k j i) := by
  apply (row_bound q _ _ _).trans
  by_cases he : i ≡ j [MOD q]
  · rw [charge,charge,ite_eq_left he,ite_eq_left he,ite_eq_left he.symm]
    have := h.bound
    have := h.nn i
    have := h.nn j
    have := h.kn i
    have := h.kn j
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    apply (mul_le_mul (h.single i) (h.single j) (sq_nonneg _) (by positivity)).trans
    apply le_trans (b := A^2 * (p i*k j * (p j*k i)))
    · exact le_of_eq (by ring)
    rw [mul_pow A]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i*k j - p j*k i)]) (sq_nonneg _)
  have he' : ¬ j ≡ i [MOD q] := fun h => he h.symm
  simp [charge,he,he']
theorem ClassBound.charge_sum (h : ClassBound q b p k A D) (S : Finset ℕ) :
    ∑ i ∈ S, ∑ j ∈ S, charge q p k i j ≤ D * ∑' i, p i := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.total.sum_le_tsum S (fun i _ => h.nn i)) h.uniform)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  simp only [charge,← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.classSum S i) (h.nn _)
variable [NeZero q]
theorem ClassBound.finite (h : ClassBound q b p k A D) (S : Finset ℕ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, χ n * b n‖^2) ≤
      (q:ℝ) * A * (2 * (D * ∑' i, p i)) := by
  rw [orthogonal_square]
  have hs := h.charge_sum S
  have he : (∑ i ∈ S, ∑ j ∈ S, (row q b i j).re) ≤
      A * (2 * (D * ∑' i, p i)) := by
    apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h.cross i j))).trans
    simp only [← mul_sum,sum_add_distrib]
    rw [sum_comm (f:=fun i j => charge q p k j i),two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hs hs) h.bound
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
      (mul_nonneg h.bound (mul_nonneg (by norm_num) (mul_nonneg h.uniform (tsum_nonneg h.nn)))))
theorem ClassBound.energy (h : ClassBound q b p k A D) :
    (∑ χ : DirichletCharacter ℂ q, ‖spectrum q χ b‖^2) ≤
      (q:ℝ) * A * (2 * (D * ∑' i, p i)) := by
  have hs (χ : DirichletCharacter ℂ q) : Summable (fun n : ℕ => χ n*b n) := by
    apply Summable.of_norm_bounded h.series.norm
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  exact le_of_tendsto (tendsto_finsetSum (ι:=DirichletCharacter ℂ q) univ
    (fun χ _ => (hs χ).hasSum.norm.pow 2)) (Eventually.of_forall (fun S => h.finite S))
end
end GLPrime.Eisen.Quartic.Rise
end

end Ogp01AnglesFixedProof
end SignedDelta
