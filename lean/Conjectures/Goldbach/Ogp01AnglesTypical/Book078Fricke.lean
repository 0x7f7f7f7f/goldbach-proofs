import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book032Band
import Conjectures.Goldbach.Ogp01AnglesTypical.Book053Residual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book075Isolation
import Conjectures.Goldbach.Ogp01AnglesTypical.Book077Central
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Fricke.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open General (Tiny)
variable {P₀ : WeakFEPair ℂ}
def shift (k : ℕ) (s : ℂ) := s+((k:ℂ)-1)/2
def params (k : ℕ) : Fin 2 → ℕ := ![k-1,k+1]
lemma params_bound (k : ℕ) : ∀ i, params k i ≤ 24*(k+1) := by
  intro i
  fin_cases i <;> simp [params] <;> omega
lemma factor_eq (hk : 2 ≤ k) (s : ℂ) : factor (params k) s = Gammaℂ (shift k s) := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one,factor,Fin.prod_univ_two]
  rw [show params k 0 = k-1 from rfl, show params k 1 = k+1 from rfl,shift,
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_add,Nat.cast_one]
  congr 2
  ring
def speed (M n : ℕ) := (2*π/M:ℝ)*n
omit [NeZero M] in
lemma scale_term (hf : f 0 = 0) (k M : ℕ) (s : ℂ) (n : ℕ) :
    f n / (↑(speed M n):ℂ)^(shift k s) =
      ((M:ℂ)^(shift k s) * (2*π:ℂ)^(-shift k s)) * LSeries.term (normalized k f) s n := by
  by_cases hn : n = 0
  · simp [hn,hf,LSeries.term]
  have hp : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n:ℂ)^(shift k s) = (n:ℂ)^s * (↑((n:ℝ)^(((k:ℝ)-1)/2)):ℂ) := by
    rw [shift,cpow_add _ _ hp,ofReal_cpow (Nat.cast_nonneg _)]
    push_cast;rfl
  rw [speed,ofReal_mul,mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity),ofReal_natCast,
    ofReal_natCast,he,LSeries.term_of_ne_zero hn,normalized,cpow_neg]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
lemma speed_sum (hf : f 0 = 0) (hs : LSeriesSummable (normalized k f) s) :
    Summable fun n => ‖f n‖ / (speed M n)^(shift k s).re := by
  have ht : Summable (LSeries.term (normalized k f) s) := hs
  refine (ht.mul_left ((M:ℂ)^(shift k s) * (2*π:ℂ)^(-shift k s))).norm.congr fun n => ?_
  rw [← scale_term hf]
  by_cases hn : n = 0
  · simp [hn,hf]
  have h : 0 < speed M n := by have := NeZero.pos M;have := Nat.pos_of_ne_zero hn;unfold speed;positivity
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos h]
theorem mellin_eq (hf : Fourier f) (h₀ : f 0 = 0) (hk : 2 ≤ k) (ht : Tiny (normalized k f))
    (hs : 1 < s.re) :
    mellin (axis M f) (shift k s) =
      (M:ℂ)^(shift k s) * factor (params k) s / 2 * LSeries (normalized k f) s := by
  have hn (n : ℕ) : f n = 0 ∨ 0 < speed M n := by
    by_cases h : n = 0
    · left;exact h ▸ h₀
    right;have := NeZero.pos M;have := Nat.pos_of_ne_zero h;unfold speed;positivity
  have hh : 0 < (shift k s).re := by simp [shift];linarith [Nat.cast_nonneg (α:=ℝ) k]
  have ha := hasSum_mellin (F:=axis M f) hn hh (fun t ht' => by
    refine (hf _ (point_pos (M:=M) ht')).hasSum.congr_fun fun n => ?_
    rw [term_eqn,speed]
    congr 3
    ring) (speed_sum h₀ (ht.sum hs))
  rw [← ha.tsum_eq,LSeries,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_div_assoc,scale_term h₀,factor_eq hk,Gammaℂ_def]
  ring
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Normalized
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open General (Tiny)
variable {P₀ : WeakFEPair ℂ}
def plainL (P₀ : WeakFEPair ℂ) (k M : ℕ) (s : ℂ) :=
  2 * P₀.Λ (shift k s) * (M:ℂ)^(-shift k s) * (factor (params k) s)⁻¹
lemma plain_diff (hp : IsStrongFEPair P₀) (k : ℕ) : Differentiable ℂ (plainL P₀ k M) := by
  have hv : Differentiable ℂ (shift k) := differentiable_id.add_const _
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  exact (((hp.differentiable_Λ.comp hv).const_mul _).mul
    (hv.neg.const_cpow (.inl hm))).mul (inv_factor_diff _)
lemma Conditions.direct (hc : Conditions P₀ M k f g w) (hf : Fourier f) (h₀ : f 0 = 0)
    (hk : 2 ≤ k) (ht : Tiny (normalized k f)) (hs : 1 < s.re) :
    plainL P₀ k M s = LSeries (normalized k f) s := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hh := cpow_ne_zero_iff.mpr (.inl hm : (M:ℂ) ≠ 0 ∨ shift k s = 0)
  have hh' := factor_ne (params k) (by linarith : 0 < s.re)
  rw [plainL,hc.strong.Λ_eq,hc.left,mellin_eq hf h₀ hk ht hs,cpow_neg]
  field_simp
def conductor (M : ℕ) : ℝ := 2*Real.log M
lemma scale_ratio (z : ℂ) :
    (M:ℂ)^(shift k (1/2+z)) * (M:ℂ)^(-shift k (1/2-z)) =
      cexp (↑(conductor M)*z) := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [← cpow_add _ _ hm,cpow_def_of_ne_zero hm,conductor,← ofReal_natCast M,
    ← ofReal_log (by positivity)]
  push_cast
  unfold shift
  ring_nf
lemma Conditions.reflected (hc : Conditions P₀ M k f g w) (hg : Fourier g) (h₀ : g 0 = 0)
    (hk : 2 ≤ k) (ht : Tiny (normalized k g)) (hz : z.re = 1) :
    plainL P₀ k M (1/2-z) =
      Smoothed.dual (transform (params k)) (conductor M) w z * LSeries (normalized k g) (1/2+z) := by
  have he : shift k (1/2-z) = ↑P₀.k - shift k (1/2+z) := by
    rw [hc.weight,ofReal_natCast,shift,shift]
    ring
  rw [plainL,he,P₀.functional_equation,hc.unit,hc.strong.symm_Λ_eq,hc.right,
    mellin_eq hg h₀ hk ht (by simp [hz]),smul_eq_mul,← he,Smoothed.dual,transform,
    ← scale_ratio (M:=M) (k:=k)]
  ring
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open General (Tiny)
variable {P₀ : WeakFEPair ℂ}
lemma completed_bounds (hp : IsStrongFEPair P₀) (a b : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a.re ≤ z.re → z.re ≤ b.re → ‖P₀.Λ z‖ ≤ C := by
  let U (s : ℂ) (x : ℝ) := (x:ℂ)^(s-1) • P₀.f x
  have hi (s : ℂ) : IntegrableOn (U s) (Ioi 0) := (hp.hasMellin s).1
  let H := fun x => ‖U a x‖ + ‖U b x‖
  have hH : IntegrableOn H (Ioi 0) := (hi a).norm.add (hi b).norm
  refine ⟨∫ x in Ioi 0, H x,integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)),
    fun z hz hz' => ?_⟩
  rw [hp.Λ_eq,mellin]
  apply norm_integral_le_of_norm_le hH
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  dsimp only [H,U]
  simp only [norm_smul,norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]
  rcases le_total x 1 with h|h
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx h
      (sub_le_sub_right hz _)) (norm_nonneg _)
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h
    (sub_le_sub_right hz' _)) (norm_nonneg _)
def cutOff (F : ℂ → ℂ) (z : ℂ) := if z.re ∈ Icc (-(1/2:ℝ)) (3/2) then F z else 0
lemma growth (hp : IsStrongFEPair P₀) (hk : 2 ≤ k) :
    ∃ G : ℂ → ℂ, FiniteGrowth G ∧
      ∀ z : ℂ, z.re ∈ Icc (-(1/2:ℝ)) (3/2) → G z = plainL P₀ k M z := by
  let H := fun z : ℂ => 2 * P₀.Λ (shift k z) * (M:ℂ)^(-shift k z)
  obtain ⟨C,hC,h⟩ := completed_bounds hp (shift k (-(1/2))) (shift k (3/2))
  have hh : FiniteGrowth (cutOff H) := by
    refine ⟨2*C,0,by positivity,fun z => ?_⟩
    rw [pow_zero,mul_one,cutOff]
    split
    next hz =>
      have hn : 0 ≤ (shift k z).re := by
        simp [shift]
        linarith [hz.1,show (2:ℝ) ≤ k by exact_mod_cast hk]
      have hm : ‖(M:ℂ)^(-shift k z)‖ ≤ 1 := by
        have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
        rw [← ofReal_natCast M,norm_cpow_eq_rpow_re_of_pos hM,neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast NeZero.pos M)
          (neg_nonpos.mpr hn)
      have hu := h (shift k z) (by simp [shift];linarith [hz.1]) (by simp [shift];linarith [hz.2])
      dsimp only [H]
      rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
      exact (mul_le_of_le_one_right (by positivity) hm).trans
        ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤2)).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    rw [norm_zero];positivity
  refine ⟨_,hh.mul (inv_factor_growth (params k)),fun z hz => ?_⟩
  rw [cutOff,ite_eq_left hz]
  rfl
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Maximum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open General (Tiny)
variable {P₀ : WeakFEPair ℂ}
theorem maximum {F G : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : FiniteGrowth G)
    (he : ∀ z : ℂ, z.re ∈ Icc (-(1/2:ℝ)) (3/2) → G z = F z) (d : ℕ)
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
  · obtain ⟨C,hC⟩ := pl_growth hg d
    refine ⟨1,by linarith [Real.pi_gt_three],C,hC.congr' ?_ .rfl⟩
    have hu : ∀ᶠ z : ℂ in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2)),
        z ∈ re ⁻¹' Ioo (-(1/2:ℝ)) (3/2) :=
      (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
    filter_upwards [hu] with z hz
    change -(1/2:ℝ) < z.re ∧ z.re < 3/2 at hz
    rw [he z ⟨hz.1.le,hz.2.le⟩]
  · intro s hs
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s hs.ge) d)]
    exact h₁ s hs
  intro s hs
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s (by linarith)) d)]
  exact h₂ s hs
lemma Conditions.lower (hc : Conditions P₀ M k f g w) (hg : Fourier g) (h₀ : g 0 = 0)
    (hk : 2 ≤ k) (ht : Tiny (normalized k g)) (hw : ‖w‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = -(1/2:ℝ) → ‖plainL P₀ k M z‖ ≤ C * ‖z+2‖^2 := by
  obtain ⟨B,hB,hb⟩ := Adjoint.bound_series _ (ht.sum (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := transform_growth _ (params_bound k)
  refine ⟨Real.exp (conductor M) * D * 2^2 * B,by positivity,fun z hz => ?_⟩
  let v := 1/2-z
  have hv : v.re = 1 := by simp [v,hz];norm_num
  have hm := hc.reflected hg h₀ hk ht hv
  rw [show 1/2-v = z by dsimp [v];ring] at hm
  rw [hm,Smoothed.dual,norm_mul,norm_mul,norm_mul,hw,one_mul,norm_exp,
    re_ofReal_mul,hv,mul_one]
  have h₁ : 1+|v.im| ≤ 2 * ‖z+2‖ := by
    have hh := abs_im_le_norm (z+2)
    simp only [v,sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg]
    simp at hh
    linarith [slope_size hz.ge]
  have h₂' := hd 1 (by simp) v hv
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hD)) (Real.exp_pos _).le)
    (hb _ (show (1/2+v).re = 3/2 by simp [hv];norm_num)) (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)
end GLPrime.Eisen.Higher.Fricke
end
end

-- Fricke.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Fricke
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DM
open Complex
variable {B M : ℕ} {g f : ℕ → ℂ} {r l : ℤ}
open Asymptotics MeasureTheory Set
open Rankin (tw)
variable [NeZero M]
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open General (Tiny)
variable {P₀ : WeakFEPair ℂ}
lemma Conditions.middle (hc : Conditions P₀ M k f g w)
    (hf : Fourier f) (hf₀ : f 0 = 0) (hg : Fourier g) (hg₀ : g 0 = 0) (hk : 2 ≤ k)
    (ht : Tiny (normalized k f)) (hu : Tiny (normalized k g)) (hw : ‖w‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc (-1:ℝ) 1, PolyAt (fun z => plainL P₀ k M (1/2+z)) C 2 σ := by
  obtain ⟨G,hG,hG'⟩ := growth (M:=M) hc.strong hk
  obtain ⟨B,hB,hb⟩ := Adjoint.bound_series _ (ht.sum (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := hc.lower hg hg₀ hk hu hw
  let C := max D B
  have hC : 0 ≤ C := hD.trans (le_max_left _ _)
  have h₁ (z : ℂ) (hz : z.re = -(1/2:ℝ)) :
      ‖plainL P₀ k M z‖ ≤ C * ‖z+2‖^2 :=
    (hd z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₂' (z : ℂ) (hz : z.re = 3/2) :
      ‖plainL P₀ k M z‖ ≤ C * ‖z+2‖^2 := by
    rw [hc.direct hf hf₀ hk ht (by linarith)]
    exact ((hb z hz).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hC (one_le_pow₀ (slope_size (by linarith))))
  refine ⟨C*4^2,by positivity,fun σ hs z hz => ?_⟩
  have hl : -(1/2:ℝ) ≤ (1/2+z).re := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.1]
  have hr : (1/2+z).re ≤ 3/2 := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.2]
  have h₀ := Fricke.maximum (plain_diff hc.strong k) hG hG' 2 h₁ h₂' hl hr
  have hv : ‖1/2+z+2‖ ≤ 4*(1+|z.im|) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    have h₂'' : (1/2+z+2).re ≤ 4 := by rw [add_re];norm_num;linarith [hs.2]
    have h₃ : 0 ≤ (1/2+z+2).re := by rw [add_re];norm_num;linarith [hs.1]
    rw [abs_of_nonneg h₃,show (1/2+z+2).im = z.im by simp]
    linarith [abs_nonneg z.im]
  refine h₀.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC
open Rankin (tw)
theorem reflection [NeZero Q] [NeZero B] (hf : Form N k (1:DirichletCharacter ℂ N) f)
    (hd : N ∣ B^2) (hg : Opposite B k f g) (hc : B.Coprime Q)
    {α : DirichletCharacter ℂ Q} (ha : α.IsPrimitive) :
    ∃ L : ℂ → ℂ, Reflection (tw α (normalized k f)) (tw α⁻¹ (normalized k g))
      (transform (params k)) (conductor (B*Q)) (epsilon B k α) L := by
  obtain ⟨P,hP⟩ := pair hf hd hg hc ha
  have ht : Tiny (normalized k (tw α f)) := by rw [norm_tw];exact (wave_tiny hf.wave).twist _
  have hu : Tiny (normalized k (tw α⁻¹ g)) := by rw [norm_tw];exact (hg.tiny hf hd).twist _
  have h₁ := twist_fourier hf.summ α
  have h₂ := twist_fourier hg.summ α⁻¹
  have h₃ : tw α f 0 = 0 := by simp [tw,hf.zero]
  have h₄ : tw α⁻¹ g 0 = 0 := by simp [tw,hg.zero]
  rw [← norm_tw,← norm_tw]
  refine ⟨fun z => plainL P k (B*Q) (1/2+z),(plain_diff hP.strong k).comp
    (by fun_prop : Differentiable ℂ (fun z : ℂ => 1/2+z)),?_,
    fun z hz => hP.direct h₁ h₃ hf.weight ht (by simp [hz]),fun z hz => ?_⟩
  · obtain ⟨C,hC,h⟩ := hP.middle h₁ h₃ h₂ h₄ hf.weight ht hu (epsilon_norm hc ha k)
    exact ⟨C,2,hC,h⟩
  rw [← sub_eq_add_neg]
  exact hP.reflected h₂ h₄ hf.weight hu hz
end GLPrime.Eisen.Higher.Fricke
end
end

-- Five.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
theorem combine {F G : ℂ → ℂ} {A B σ : ℝ} {j k : ℕ}
    (hf : PolyAt F A j σ) (hg : PolyAt G B k σ) :
    PolyAt (fun z => F z * G z) (A*B) (j+k) σ := by
  intro z hz
  rw [norm_mul,pow_add,mul_mul_mul_comm (A:ℝ)]
  exact mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hf z hz))
theorem strip_mul {F G : ℂ → ℂ} (hf : Strip F) (hg : Strip G) :
    Strip (fun z => F z * G z) := by
  obtain ⟨A,j,ha,h⟩ := hf.growth
  obtain ⟨B,k,hb,g⟩ := hg.growth
  exact ⟨fun z hz => (hf.diff z hz).mul (hg.diff z hz),A*B,j+k,by positivity,
    fun σ hs => combine (h _ hs) (g _ hs)⟩
lemma unscale (h : Reflection (u₀ • a₀) b₀ H d₀ u₁ F) (hn : u₀ ≠ 0) :
    Reflection a₀ b₀ H d₀ (u₁/u₀) (fun z => F z / u₀) := by
  obtain ⟨A,k,ha,hg⟩ := h.growth
  refine ⟨h.diff.div_const _,⟨A/‖u₀‖,k,by positivity,fun σ hs z hz => ?_⟩,fun z hz => ?_,fun z hz => ?_⟩
  · rw [norm_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg _ hs _ hz) (norm_nonneg _)
  · rw [h.right z hz,LSeries_smul,mul_div_cancel_left₀ _ hn]
  rw [h.left z hz,dual,dual]
  ring
lemma reflect_mul (h : Reflection a₀ b₀ H d₀ u₀ F)
    (g : Reflection a₁ b₁ G d₁ u₁ J)
    (ha : ∀ s : ℂ, 1 < s.re → LSeriesSummable a₀ s)
    (ha' : ∀ s : ℂ, 1 < s.re → LSeriesSummable a₁ s)
    (hb : Tiny b₀) (hb' : Tiny b₁) :
    Reflection (LSeries.convolution (a₀) (a₁)) (LSeries.convolution (b₀) (b₁)) (fun z => H z * G z) (d₀+d₁) (u₀*u₁)
      (fun z => F z * J z) := by
  obtain ⟨B,j,ht,hh⟩ := h.growth
  obtain ⟨C,k,hc,hr⟩ := g.growth
  refine ⟨h.diff.mul g.diff,⟨B*C,j+k,by positivity,fun σ hσ =>
    combine (hh σ hσ) (hr σ hσ)⟩,fun z hz => ?_,fun z hz => ?_⟩
  · rw [h.right z hz,g.right z hz,LSeries_convolution' (ha _ (by simp [hz])) (ha' _ (by simp [hz]))]
  rw [h.left z hz,g.left z hz,LSeries_convolution' (hb.sum (by simp [hz])) (hb'.sum (by simp [hz])),
    dual,dual,dual,ofReal_add,add_mul _ _ z,exp_add]
  ring
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog
open GLPrime.Eisen.Higher.Additive (single single_eq)
open Quartic (tauD tauD_nn tauD_dvd mul_at_pow)
open GLPrime.Line.Series (norm_mult divisor_bound)
open scoped ArithmeticFunction.Moebius
variable {h i : ℕ}
def two : ArithmeticFunction ℂ := ⟨value,value_zero⟩
def units : ArithmeticFunction ℂ :=
  ⟨plain,ite_eq_right (fun h => (OffDiagonal.clean_pos h).false)⟩
def adj : ArithmeticFunction ℂ :=
  ⟨single,by rw [single_eq,ite_eq_right (fun h => (OffDiagonal.clean_pos h).false)]⟩
def mob : ArithmeticFunction ℂ := (μ : ArithmeticFunction ℂ)
def three := units * adj * mob
def five := two * three
lemma two_mul : two.IsMultiplicative :=
  ⟨value_one,fun h => norm_mult data.form h⟩
lemma units_mul : units.IsMultiplicative := by
  change plain 1 = 1 ∧ ∀ {m n : ℕ}, m.Coprime n → plain (m*n) = plain m * plain n
  refine ⟨by simp [plain],fun {m n} _ => ?_⟩
  simp only [plain,Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all
lemma adj_mul : adj.IsMultiplicative := by
  change single 1 = 1 ∧ ∀ {m n : ℕ}, m.Coprime n → single (m*n) = single m * single n
  refine ⟨by simp [single_eq,(Sym.coeff_mul 2).map_one],fun {m n} h => ?_⟩
  simp only [single_eq,Nat.coprime_mul_iff_left,(Sym.coeff_mul 2).map_mul_of_coprime h]
  split_ifs <;> simp_all
lemma mob_mul : mob.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
lemma three_mul : three.IsMultiplicative := (units_mul.mul adj_mul).mul mob_mul
lemma five_mul : five.IsMultiplicative := two_mul.mul three_mul
@[simp] theorem five_zero : five 0 = 0 := ArithmeticFunction.map_zero
@[simp] theorem five_one : five 1 = 1 := five_mul.map_one
lemma units_apply (n : ℕ) : units n = (1 : DirichletCharacter ℂ base) n := by
  change plain n = _
  unfold plain
  split
  next h => exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)).symm
  next h => exact (MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])).symm
lemma mul_eq (a b : ArithmeticFunction ℂ) : ⇑(a*b) = LSeries.convolution (⇑a) (⇑b) := by
  rw [LSeries.convolution_def]
  exact funext fun n => ArithmeticFunction.mul_apply ..
lemma three_as_reduced : ⇑three =
    Residual.reduced (1:DirichletCharacter ℂ base) (1:DirichletCharacter ℂ 1) data.k data.c := by
  have hu : ⇑units = (fun v : ℕ => ((1 : DirichletCharacter ℂ base) v : ℂ)) := funext units_apply
  have hm : ⇑mob = Rankin.tw (1:DirichletCharacter ℂ 1) (fun v : ℕ => (μ v : ℂ)) := by
    funext n
    rw [Rankin.tw,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _)),
      one_mul]
    rfl
  rw [three,mul_eq,mul_eq,hu,hm]
  rfl
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog
open GLPrime.Eisen.Higher.Additive (single single_eq)
open Quartic (tauD tauD_nn tauD_dvd mul_at_pow)
open GLPrime.Line.Series (norm_mult divisor_bound)
open scoped ArithmeticFunction.Moebius
variable {h i : ℕ}
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def Bdd (a : ArithmeticFunction ℂ) (i : ℕ) := ∀ n, ‖a n‖ ≤ tauD n ^ i
lemma Bdd.prod {a b : ArithmeticFunction ℂ} (ha : Bdd a i) (hb : Bdd b j) :
    Bdd (a*b) (i+j+1) := by
  intro n
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => a x * b y)]
  apply (norm_sum_le _ _).trans
  conv_rhs => rw [pow_succ',tauD,tau,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  rw [norm_mul]
  have h₁ := (ha d).trans
    (pow_le_pow_left₀ (tauD_nn _) (tauD_dvd hn hd) i)
  have h₂ := (hb (n/d)).trans
    (pow_le_pow_left₀ (tauD_nn _) (tauD_dvd hn (Nat.div_dvd_of_dvd hd)) j)
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (pow_nonneg (tauD_nn _) _)).trans_eq
    (pow_add (tauD n) i j).symm
lemma two_bound : Bdd two 1 := by
  refine divisor_bound (a:=two) ArithmeticFunction.map_zero
    (fun _ _ => two_mul.map_mul_of_coprime) (fun p hp j => ?_)
  rw [pow_one]
  exact value_power hp j
lemma units_bound : Bdd units 0 := by
  intro n
  change ‖plain n‖ ≤ _
  unfold plain
  split <;> simp
lemma adj_bound : Bdd adj 2 := by
  intro n
  change ‖single n‖ ≤ _
  rw [single_eq]
  split
  · exact Sym.coeff_bound _ _
  rw [norm_zero]
  positivity
lemma mob_bound : Bdd mob 0 := by
  intro n
  rw [pow_zero]
  exact Quartic.Select.mu_small n
lemma three_bound : Bdd three 4 := (units_bound.prod adj_bound).prod mob_bound
lemma five_bound : Bdd five 6 := two_bound.prod three_bound
def fee (n : ℕ) := ‖five n‖^2 * (n:ℝ)^(-cut)
@[simp] theorem fee_zero : fee 0 = 0 := by simp [fee]
@[simp] theorem fee_one : fee 1 = 1 := by simp [fee]
lemma fee_nn (n : ℕ) : 0 ≤ fee n := by unfold fee;positivity
lemma fee_mul {m n : ℕ} (h : m.Coprime n) : fee (m*n) = fee m * fee n := by
  simp only [fee,five_mul.map_mul_of_coprime h,norm_mul,mul_pow,Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring
theorem fee_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → fee n ≤ C * (n:ℝ)^(-(3/8:ℝ)) := by
  obtain ⟨D,hd,h⟩ := Quartic.div_price (by norm_num : (0:ℝ) < 1/800)
  have hd' := zero_le_one.trans hd
  refine ⟨D^12,by positivity,fun n hn => ?_⟩
  have hh := (five_bound n).trans (pow_le_pow_left₀ (tauD_nn n) (h n) 6)
  unfold fee
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (by positivity)).trans_eq
  rw [← pow_mul,show 6*2=12 by decide,mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    mul_assoc,← Real.rpow_add (by positivity)]
  norm_num [cut]
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog
open GLPrime.Eisen.Higher.Additive (single single_eq)
open Quartic (tauD tauD_nn tauD_dvd mul_at_pow)
open GLPrime.Line.Series (norm_mult divisor_bound)
open scoped ArithmeticFunction.Moebius
variable {h i : ℕ}
lemma prod_prime {a b : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hp : p.Prime) :
    (a*b) p = a p + b p := by
  simpa [sum_range_succ,ha.map_one,hb.map_one,add_comm] using mul_at_pow a b hp 1
lemma prod_two {a b : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hp : p.Prime) :
    (a*b) (p^2) = b (p^2) + a p*b p + a (p^2) := by
  rw [mul_at_pow _ _ hp]
  norm_num [sum_range_succ,ha.map_one,hb.map_one]
lemma three_prime (hp : p.Prime) (hc : p.Coprime base) : three p = single p := by
  rw [three,prod_prime (units_mul.mul adj_mul) mob_mul hp,prod_prime units_mul adj_mul hp]
  change plain p + single p + (ArithmeticFunction.moebius p : ℂ) = _
  rw [plain,ite_eq_left hc,ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring
lemma three_two (hp : p.Prime) (hc : p.Coprime base) : three (p^2) = single (p^2) := by
  rw [three,prod_two (units_mul.mul adj_mul) mob_mul hp,prod_two units_mul adj_mul hp,
    prod_prime units_mul adj_mul hp]
  change (ArithmeticFunction.moebius (p^2) : ℂ) +
    (plain p + single p) * (ArithmeticFunction.moebius p : ℂ) +
    (single (p^2) + plain p * single p + plain (p^2)) = _
  rw [plain,ite_eq_left hc,plain,ite_eq_left (hc.pow_left 2),ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_prime_pow hp (by decide : 2 ≠ 0)]
  norm_num
  ring
lemma five_prime (hp : p.Prime) (hc : p.Coprime base) : five p = value p + single p := by
  rw [five,prod_prime two_mul three_mul hp,three_prime hp hc]
  rfl
lemma five_two (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    five (p^2) = single p * five p := by
  rw [five_prime hp hc,five,prod_two two_mul three_mul hp,three_prime hp hc,three_two hp hc]
  change single (p ^ 2) + value p * single p + value (p ^ 2) = _
  rw [single_two hp hc,value_two ht hp hc,← single_value ht hp hc]
  ring
lemma trace_bd (hp : p.Prime) : ‖single p‖ ≤ 5 := by
  have h : ‖single p‖ ≤ tauD p ^ 2 := adj_bound p
  exact h.trans (by norm_num [tauD,Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,
    Nat.Prime.divisors hp,hp.ne_one.symm])
lemma fee_sq (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    fee (p^2) ≤ 25 * fee p := by
  rw [fee,fee,Nat.cast_pow,five_two ht hp hc,norm_mul,mul_pow,← mul_assoc]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (trace_bd hp) 2).trans_eq
      (by norm_num)) (sq_nonneg _)
  · exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos)
      (le_self_pow₀ (by exact_mod_cast hp.one_le) (by decide))
      (by unfold cut;norm_num)
  · positivity
  positivity
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Sum
section
namespace GLPrime.BaseFiveSum
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseFiveSum
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog
open GLPrime.Eisen.Higher.Additive (single single_eq)
open Quartic (tauD tauD_nn tauD_dvd mul_at_pow)
open GLPrime.Line.Series (norm_mult divisor_bound)
open scoped ArithmeticFunction.Moebius
variable {h i : ℕ}
def surplus (f : ℕ → ℝ) (p : ℕ) := ∑' n : ℕ, f (p^(n+1))
theorem multiplicative_sum {f : ℕ → ℝ} (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hn : ∀ n, 0 ≤ f n)
    (hm : ∀ {m n}, m.Coprime n → f (m*n) = f m * f n)
    (hp : ∀ p : Nat.Primes, Summable (fun n : ℕ => f (p.val^n)))
    (ht : Summable (fun p : Nat.Primes => surplus f p.val)) : Summable f := by
  have hs : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p^n)‖) :=
    fun h => (hp ⟨_,h⟩).norm
  have hi : Summable (Set.indicator {p | Nat.Prime p} (surplus f)) :=
    summable_subtype_iff_indicator.mp ht
  have he (p : ℕ) : 0 ≤ surplus f p := tsum_nonneg (fun _ => hn _)
  apply summable_of_sum_range_le hn (c:=Real.exp
    (∑' n : ℕ, Set.indicator {p | Nat.Prime p} (surplus f) n))
  intro N
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h₁ hm hs N).2
  have hv : Summable (Set.indicator N.smoothNumbers f) :=
    summable_subtype_iff_indicator.mp hh.summable
  have hL : ∑ n ∈ range N, f n ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p^k) := by
    rw [← hh.tsum_eq,GLPrime.BaseFiveSum.tsum_subtypeBase]
    apply le_trans _ (hv.sum_le_tsum (range N)
      (fun i _ => Set.indicator_nonneg (fun n _ => hn n) i))
    exact sum_le_sum fun n h => by
      by_cases hx : n=0
      · rw [hx,h₀];exact Set.indicator_nonneg (fun n _ => hn n) _
      rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hx) (mem_range.mp h))]
  apply hL.trans
  apply le_trans (b:=∏ p ∈ N.primesBelow, Real.exp (surplus f p))
  · apply prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => hn _)
    intro p h
    rw [(hp ⟨p,Nat.prime_of_mem_primesBelow h⟩).tsum_eq_zero_add]
    simp only [pow_zero,h₁]
    exact (add_comm _ _).trans_le (Real.add_one_le_exp _)
  rw [← Real.exp_sum,Real.exp_le_exp]
  apply le_trans _ (hi.sum_le_tsum N.primesBelow
    (fun i _ => Set.indicator_nonneg (fun n _ => he n) i))
  exact sum_le_sum fun _ h => by rw [Set.indicator_of_mem (Nat.prime_of_mem_primesBelow h)]
lemma cofinite_clean : ∀ᶠ p : Nat.Primes in cofinite, p.val.Coprime base := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.coe_injective.tendsto_cofinite
  filter_upwards [h.eventually (eventually_gt_atTop base)] with p hp
  exact p.property.coprime_iff_not_dvd.mpr (fun hd => hp.not_ge (Nat.le_of_dvd base_pos hd))
theorem fee_prime_sum (ht : Trivial) (hz : Thin cut) :
    Summable (fun p : Nat.Primes => fee p.val) := by
  apply (Summable.subtype hz Nat.Prime).congr_cofinite
  filter_upwards [cofinite_clean (Δ₀:=Δ₀)] with p hp
  change (linear p.val).re * (p.val:ℝ)^(-cut) = fee p.val
  rw [fee,five_prime p.property hp,linear_at ht p.property hp,Complex.ofReal_re]
def ratio (n : ℕ) := (n:ℝ)^(-(3/8:ℝ))
theorem ratio_nn (n : ℕ) : 0 ≤ ratio n := by unfold ratio;positivity
theorem ratio_small {n : ℕ} (h : 2 ≤ n) : ratio n < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
theorem ratio_le (p : Nat.Primes) : ratio p.val ≤ ratio 2 :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.property.two_le) (by norm_num)
theorem ratio_cube : Summable (fun p : Nat.Primes => ratio p.val ^ 3) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(9/8:ℝ) < -1)
  apply (h.subtype Nat.Prime).congr
  intro p
  dsimp only [ratio]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
theorem all_price {C : ℝ} (h : ∀ n : ℕ, 0 < n → fee n ≤ C * ratio n)
    (p : Nat.Primes) (n : ℕ) : fee (p.val^n) ≤ C * ratio p.val^n := by
  apply (h _ (pow_pos p.property.pos _)).trans_eq
  rw [ratio,ratio,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    mul_comm (n:ℝ),Real.rpow_mul_natCast (by positivity)]
theorem power_sum (p : Nat.Primes) : Summable (fun n : ℕ => fee (p.val^n)) := by
  obtain ⟨C,_,hc⟩ := fee_price
  apply Summable.of_nonneg_of_le (fun _ => fee_nn _) (all_price hc p)
  exact (summable_geometric_of_lt_one (ratio_nn _) (ratio_small p.property.two_le)).mul_left C
theorem tail_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, 0 < n → fee n ≤ C * ratio n) (p : Nat.Primes) :
    ∑' n : ℕ, fee (p.val^(n+3)) ≤
      (C * ∑' n : ℕ, ratio 2 ^ n) * ratio p.val ^ 3 := by
  have h₁ := (summable_nat_add_iff 3).mpr (power_sum p)
  have h₂ := summable_geometric_of_lt_one (ratio_nn 2) (ratio_small (le_refl 2))
  rw [← tsum_mul_left,← tsum_mul_right]
  apply h₁.tsum_le_tsum _ ((h₂.mul_left C).mul_right _)
  intro n
  apply (all_price h p (n+3)).trans
  rw [pow_add,mul_assoc]
  have := ratio_nn p.val
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ this (ratio_le p) n) (by positivity)) hc
theorem fee_sum (ht : Trivial) (hz : Thin cut) : Summable fee := by
  obtain ⟨C,hc,h⟩ := fee_price
  have hp := fee_prime_sum ht hz
  apply multiplicative_sum fee_zero fee_one fee_nn fee_mul power_sum
  apply Summable.of_norm_bounded_eventually
    ((hp.mul_left 26).add (ratio_cube.mul_left (C * ∑' n : ℕ, ratio 2 ^ n)))
  filter_upwards [cofinite_clean (Δ₀:=Δ₀)] with p hp'
  rw [Real.norm_of_nonneg (show 0 ≤ surplus fee p.val from tsum_nonneg (fun _ => fee_nn _))]
  have hh := (summable_nat_add_iff 1).mpr (power_sum p)
  rw [surplus,← hh.sum_add_tsum_nat_add 2,sum_range_succ,sum_range_one]
  simp only [Nat.zero_add,pow_one,Nat.add_assoc,Pi.add_apply]
  linarith [fee_sq ht p.property hp',tail_bound hc h p]
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Input
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable [NeZero B]
lemma principal (n : ℕ) :
    (1:DirichletCharacter ℂ B).primitiveCharacter n = (1:DirichletCharacter ℂ 1) n := by
  rw [primitiveCharacter_one]
  have he (d : ℕ) (hd : d = 1) : (1:DirichletCharacter ℂ d) n = (1:DirichletCharacter ℂ 1) n := by
    subst d;rfl
  exact he _ conductor_one
lemma input_eq (α : DirichletCharacter ℂ Q) (k : ℕ) (f : ℕ → ℂ) :
    input α (1:DirichletCharacter ℂ B) k f =
      tw α (reduced (1:DirichletCharacter ℂ B) (1:DirichletCharacter ℂ 1) k f) := by
  rw [input,reduced,reduced,remove,remove,Residual.tw_conv,Residual.tw_conv]
  refine congrArg₂ LSeries.convolution ?_ ?_
  · refine congrArg₂ LSeries.convolution ?_ ?_
    · funext n;exact combine_nat (1:DirichletCharacter ℂ B) α n
    funext n
    rw [tw,Adjoint.mark,Adjoint.mark,combine_nat]
    ring
  funext n
  rw [tw,tw,tw,combine_nat,principal,mul_assoc]
lemma odd_arch [NeZero Q] (ha : α.Odd) :
    archChoice α (1:DirichletCharacter ℂ B) = false := by
  rw [archChoice,Adjoint.parity,decide_eq_false_iff_not,DirichletCharacter.Even]
  rw [General.combine_unit _ _ (isUnit_one.neg)]
  simp only [map_neg,map_one,primitiveCharacter_one,MulChar.one_apply (isUnit_one.neg),mul_one]
  rw [show α (-1) = -1 from ha]
  norm_num
lemma direct_sum (α : DirichletCharacter ℂ Q) (hc : Form N k (1:DirichletCharacter ℂ N) f)
    (hs : 1 < s.re) :
    LSeriesSummable (tw α (reduced (1:DirichletCharacter ℂ B)
      (1:DirichletCharacter ℂ 1) k f)) s := by
  rw [← input_eq]
  exact Residual.reduced_sum _ _ hc hs
lemma three_twisted {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀] (ht : SecondLog.Trivial)
    (α : DirichletCharacter ℂ Q) (hs : 1 < s.re) : LSeriesSummable (tw α three) s := by
  rw [three_as_reduced]
  exact direct_sum α ht hs
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Adjoint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
abbrev modulus (B : ℕ) := B^3*1
lemma divides_modulus (B : ℕ) : B ∣ modulus B :=
  dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) (dvd_mul_right _ _)
lemma charge_pos (B : ℕ) [NeZero B] : 0 < charge (B^3) 1 :=
  div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (width_pos ..))
theorem adjoint [NeZero B] (hc : Form N k (1:DirichletCharacter ℂ N) f)
    (hn : ¬HolShift.HasCM f) (hd : N ∣ B) (u : (ZMod (modulus B))ˣ) :
    ∃ g : ℕ → ℂ, Tiny g ∧ g 0 = 0 ∧
      ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (modulus B)),
        1 < Q → ZMod.unitOfCoprime Q h = u → α.IsPrimitive → α.Odd →
        ∃ (ω : ℂ) (F : ℂ → ℂ), ‖ω‖ = charge (B^3) 1 ∧
          Reflection (tw α (reduced (1:DirichletCharacter ℂ B) (1:DirichletCharacter ℂ 1) k f))
            (tw α⁻¹ g) (transform (Adjoint.params k false))
            (3*Real.log Q + 3*Real.log (modulus B)) ω F := by
  let ψ : DirichletCharacter ℂ B := 1
  have hN : N*B^2 ∣ B^3 := by
    rw [show B^3 = B * B^2 by ring]
    exact Nat.mul_dvd_mul hd (dvd_refl _)
  have hf : Form (1*N) k (General.combine ((1:DirichletCharacter ℂ 1),
      (1:DirichletCharacter ℂ N))) f := by
    simp only [General.combine,map_one,mul_one]
    exact (show ∀ A, A = N → Form A k (1:DirichletCharacter ℂ A) f from
      fun A e => by subst A;exact hc) (1*N) (one_mul _)
  obtain ⟨a,b,_,hb,he⟩ := Residual.fixed ψ hN (dvd_refl (B^3))
    (Nat.coprime_one_left _) hf u
  refine ⟨Residual.rev ψ 1 b,Residual.rev_norm ψ 1 hb,Residual.rev_zero ..,?_⟩
  intro Q hQ α h hq hu hp ho
  have hv : Enabled Q (B^3) 1 := Or.inl ⟨rfl,hq⟩
  obtain ⟨hm,ht⟩ := he Q α h (by simp) hv hu hp
  have h₁ : Q.Coprime B := h.of_dvd_right (divides_modulus _)
  have h₂ : N ∣ Q*B := dvd_mul_of_dvd_right hd _
  obtain ⟨η,W,hη,hW⟩ := Residual.reduced_balanced hc hn h₂ hb hp h₁ hv ht hm
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  rw [Residual.exact_cost] at hW
  let m := multiplier α (B^3) 1
  have hn₀ : m ≠ 0 := norm_ne_zero_iff.mp
    ((mult_norm α h).trans_ne (Nat.cast_ne_zero.mpr (width_pos (B^3) 1).ne'))
  refine ⟨η * ↑(Real.exp (Real.log (modulus B) / 2)) / m,fun z => W (1/2+z)/m,?_,?_⟩
  · rw [norm_div,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      show ‖m‖ = (width (B^3) 1:ℝ) from mult_norm _ h]
    rfl
  have hs : 1 < (3/2:ℂ).re := by norm_num
  have hr := unscale (hW.reflection ((Residual.reduced_sum _ _ hc hs).smul _)
    (((Residual.rev_norm ψ 1 hb).twist _).sum hs)) hn₀
  unfold ψ at hr
  rw [input_eq,odd_arch ho,conductor_one,Nat.cast_one,Real.log_one,sub_zero] at hr
  exact hr
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
def arch (k : ℕ) (z : ℂ) :=
  transform (Fricke.params k) z * transform (Adjoint.params k false) z
lemma arch_strip (k : ℕ) : Strip (arch k) :=
  strip_mul (strip_transform _ (Fricke.params_bound k))
    (strip_transform _ (Adjoint.params_bound _ _))
def offset (B : ℕ) := 2*Real.log B + 3*Real.log (modulus B)
abbrev Class (B : ℕ) := (ZMod (modulus B))ˣ
def Switch (u : Class base) (g : ℕ → ℂ) : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (modulus base)),
    1 < Q → ZMod.unitOfCoprime Q h = u → α.IsPrimitive → α.Odd →
    ∃ (ω : ℂ) (F : ℂ → ℂ), ‖ω‖ = charge (base^3) 1 ∧
      Reflection (tw α five) (tw α⁻¹ g) (arch data.k) (5*Real.log Q + offset base) ω F
lemma two_sum (ht : Trivial) (α : DirichletCharacter ℂ Q) (hs : 1 < s.re) :
    LSeriesSummable (tw α two) s := ((Fricke.wave_tiny ht.wave).twist α).sum hs
lemma five_sum (ht : Trivial) (α : DirichletCharacter ℂ Q) (hs : 1 < s.re) :
    LSeriesSummable (tw α five) s := by
  rw [five,mul_eq,Residual.tw_conv]
  exact (two_sum ht α hs).convolution (three_twisted ht α hs)
lemma conductor [NeZero Q] (B : ℕ) [NeZero B] :
    Fricke.conductor (B*Q) + (3*Real.log Q+3*Real.log (modulus B)) =
      5*Real.log Q + offset B := by
  have hu : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hv : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  rw [Fricke.conductor,offset,Nat.cast_mul,Real.log_mul hu hv]
  ring
theorem switch (ht : Trivial) (u : Class base) :
    ∃ g, Tiny g ∧ g 0 = 0 ∧ Switch u g := by
  have hd : data.L ∣ base^2 := dvd_trans level_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨c,hc⟩ := Fricke.opposite ht hd
  obtain ⟨b,hb,h₀,he⟩ := adjoint ht data.nonCM level_dvd u
  have hc' := hc.tiny ht hd
  refine ⟨LSeries.convolution (normalized data.k c) (b),hc'.conv hb,LSeries.convolution_map_zero ..,?_⟩
  intro Q hQ α h hq hu hp ho
  have hm := (h.of_dvd_right (divides_modulus _)).symm
  obtain ⟨F,hF⟩ := Fricke.reflection ht hd hc hm hp
  obtain ⟨η,G,hη,hG⟩ := he Q α h hq hu hp ho
  rw [← three_as_reduced] at hG
  change Reflection (tw α two) _ _ _ _ _ at hF
  refine ⟨Fricke.epsilon base data.k α * η,fun z => F z * G z,?_,?_⟩
  · rw [norm_mul,Fricke.epsilon_norm hm hp,hη,one_mul]
  rw [five,mul_eq,Residual.tw_conv,Residual.tw_conv,← conductor]
  exact reflect_mul hF hG (fun _ => two_sum ht α) (fun _ => three_twisted ht α)
    (hc'.twist α⁻¹) (hb.twist α⁻¹)
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Nonzero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
lemma vertical {S : Set ℂ} (hf : AnalyticOnNhd ℂ F S) (hc : IsPreconnected S)
    (hw : w ∈ S) (h : ∀ z : ℂ, z.re = w.re → F z = 0) :
    Set.EqOn F 0 S := by
  refine hf.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hc hw ?_
  have ht : Tendsto (fun y : ℝ => w+I*y) (𝓝[≠] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hh := (show Continuous (fun y : ℝ => w+I*y) by fun_prop).tendsto 0
      simpa using hh.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    change w + I*y ≠ w
    simp [hn]
  apply ht.frequently
  exact Eventually.frequently (Eventually.of_forall (fun y => h _ (by simp)))
lemma vertical_nonzero (ha : ∀ s : ℂ, 1 < s.re → LSeriesSummable a₀ s) (h₁ : a₀ 1 = 1)
    (h : ∀ s : ℂ, s.re = 3/2 → LSeries a₀ s = 0) : False := by
  have hx : LSeries.abscissaOfAbsConv a₀ ≤ (↑(1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy => ha y hy)
  have hh : AnalyticOnNhd ℂ (LSeries a₀) {s : ℂ | 1 < s.re} :=
    fun z hz => LSeries_analyticOnNhd a₀ z (hx.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have he := vertical hh (convex_halfSpace_re_gt 1).isPreconnected
    (show (3/2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num) (by simpa using h)
  have hu : (fun x : ℝ => LSeries a₀ x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    exact he (show (x:ℂ) ∈ {s : ℂ | 1 < s.re} from h)
  have h₀ := (LSeries_eventually_eq_zero_iff'.mp hu).resolve_right
    (hx.trans_lt (EReal.coe_lt_top _)).ne
  exact one_ne_zero (h₁.symm.trans (h₀ 1 one_ne_zero))
theorem dual_nonzero (ha : ∀ s : ℂ, 1 < s.re → LSeriesSummable a₀ s) (h₁ : a₀ 1 = 1)
    (h : Reflection a₀ b₀ H d₀ u₀ F) : ∃ n : ℕ, 0 < n ∧ b₀ n ≠ 0 := by
  by_contra! hm
  have he (s : ℂ) : LSeries b₀ s = 0 := by
    rw [LSeries,show LSeries.term b₀ s = (fun _ => (0:ℂ)) from funext fun n => ?_,tsum_zero]
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn,hm n (Nat.pos_of_ne_zero hn),zero_div]
  have hh : Set.EqOn F 0 Set.univ := by
    refine vertical (fun z _ => h.diff.analyticAt z) isPreconnected_univ (Set.mem_univ (-1:ℂ)) ?_
    intro z hz
    have hz' : (-z).re = 1 := by simpa using congrArg Neg.neg hz
    simpa [he] using h.left (-z) hz'
  refine vertical_nonzero ha h₁ (fun z hz => ?_)
  have hu := h.right (z-1/2) (by simp [hz];norm_num)
  rw [add_sub_cancel,hh (Set.mem_univ _)] at hu
  exact hu.symm
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Witness
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
lemma witness (ht : Trivial) (u : Class base) :
    ∃ (g : ℕ → ℂ) (m : ℕ), Tiny g ∧ g 0 = 0 ∧ 0 < m ∧ g m ≠ 0 ∧ Switch u g := by
  by_cases h : ∃ (Q : ℕ) (α : DirichletCharacter ℂ Q) (h : Q.Coprime (modulus base)),
      1 < Q ∧ ZMod.unitOfCoprime Q h = u ∧ α.IsPrimitive ∧ α.Odd
  · obtain ⟨Q,α,h,hq,hu,hp,ho⟩ := h
    have _ : NeZero Q := ⟨by omega⟩
    obtain ⟨g,hg,h₀,he⟩ := switch ht u
    obtain ⟨ω,F,_,hF⟩ := he Q α h hq hu hp ho
    obtain ⟨m,hm,hn⟩ := dual_nonzero (fun _ => five_sum ht α) (by simp [tw]) hF
    exact ⟨g,m,hg,h₀,hm,fun h => hn (by rw [tw,h,mul_zero]),he⟩
  refine ⟨fun n => if n = 1 then 1 else 0,1,Tiny.of_bdd (A:=1) ?_,by simp,one_pos,by simp,?_⟩
  · intro n _
    split <;> simp
  exact fun Q _ α he hq hu hp ho => False.elim (h ⟨Q,α,he,hq,hu,hp,ho⟩)
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory Filter Set GLPrime.Smooth GLPrime.Smooth.Smoothed
open scoped FourierTransform
variable (k : ℕ)
def oddKernel (x : ℝ) := kernel (arch k) x 0
def oddPacket (u : ℝ) := Smoothed.packet (arch k) 0 0 (line 0 u)
theorem odd_fourier (u : ℝ) : 𝓕 (oddPacket k) u = oddKernel k (-2*π*u) := by
  rw [Real.fourier_eq',oddKernel,kernel,verticalInt]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,smul_eq_mul,oddPacket,Smoothed.packet,Smoothed.packet,Smoothed.bump,
    Smoothed.bump,← mul_assoc,← exp_add]
  congr 2
  unfold line
  push_cast
  ring
theorem odd_seen : ∃ y : ℝ, oddKernel k y ≠ 0 := by
  by_contra! h
  have hf : 𝓕 (oddPacket k) = 0 := funext (fun u => (odd_fourier k u).trans (h _))
  have hh : Strip (arch k) := (arch_strip k)
  have hc : Continuous (oddPacket k) := continuous_iff_continuousAt.mpr fun u =>
    (hh.packet_diff 0 0 (z := line 0 u) (by simp)).continuousAt.comp (line_cont 0).continuousAt
  have hi : Integrable (oddPacket k) := hh.integrable 0 0 (by simp)
  have hi' : Integrable (𝓕 (oddPacket k)) := by rw [hf]; exact integrable_zero _ _ _
  have he := congrFun (hc.fourierInv_fourier_eq hi hi') 0
  have hn := Edge.factor_ne (Adjoint.params k false) (s:=(2:ℂ)⁻¹) (by simp)
  have hm := Edge.factor_ne (Fricke.params k) (s:=(2:ℂ)⁻¹) (by simp)
  rw [hf,Real.fourierInv_eq'] at he
  simp [oddPacket,Smoothed.packet,Smoothed.bump,line,arch,transform,mul_inv_cancel₀ hn,mul_inv_cancel₀ hm] at he
theorem odd_cont : Continuous (oddKernel k) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  unfold oddKernel kernel verticalInt
  apply continuousAt_of_dominated (bound:=fun t => ‖oddPacket k t‖)
  · exact .of_forall fun x => ((arch_strip k).integrable x 0 (by simp)).aestronglyMeasurable
  · exact .of_forall fun x => .of_forall fun t => by
      simp [oddPacket,Smoothed.packet,bump_norm]
  · exact ((arch_strip k).integrable 0 0 (by simp)).norm
  exact .of_forall fun t => by unfold Smoothed.packet Smoothed.bump; fun_prop
theorem odd_window : ∃ y d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ z : ℝ,
    y-5*d ≤ z → z ≤ y → c ≤ ‖oddKernel k z‖^2 := by
  obtain ⟨y,hy⟩ := odd_seen k
  have hp : 0 < ‖oddKernel k y‖^2 := by positivity
  have he : ∀ᶠ z in 𝓝 y, ‖oddKernel k y‖^2/2 < ‖oddKernel k z‖^2 :=
    ((odd_cont k).norm.pow 2).continuousAt.eventually (lt_mem_nhds (by simp only [Pi.pow_apply]; linarith))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨y,r/6,‖oddKernel k y‖^2/2,by positivity,by positivity,?_⟩
  intro z hz hz'
  apply (hh (y:=z) _).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Signal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
def direct (x : ℝ) (n : ℕ) := five n * sample (fun _ => 1) x 0 n
def test (k : ℕ) (g : ℕ → ℂ) (x : ℝ) (n : ℕ) := g n * sample (arch k) x 0 n
lemma base_sum : LSeriesSummable five (3/2) :=
  GLPrime.Line.Series.divisor_summable (m:=6) five_bound (by norm_num)
lemma direct_summable (x : ℝ) : Summable (direct x) :=
  sumAt_summable one_strip five_zero base_sum x 0
def band (B q : ℕ) (x : ℝ) := 5*Real.log q + offset B - x
structure Signal (u : Class base) where
  g : ℕ → ℂ
  m : ℕ
  tiny : Tiny g
  zero : g 0 = 0
  pos : 0 < m
  ne : g m ≠ 0
  seen : ∀ (q : ℕ) [NeZero q] (h : q.Coprime (modulus base)), ZMod.unitOfCoprime q h = u →
    q.Prime → ∀ α ∈ odds q, ∀ x : ℝ,
      ‖spectrum q α (test data.k g (band base q x))‖ = ‖spectrum q α⁻¹ (direct x)‖
theorem realized (ht : Trivial) (u : Class base) : Nonempty (Signal u) := by
  obtain ⟨g,m,hg,h₀,hp,hn,he⟩ := witness ht u
  let A : ℂ := charge (base^3) 1
  have ha : A ≠ 0 := ofReal_ne_zero.mpr (charge_pos base).ne'
  refine ⟨A • g,m,hg.smul_const A,by simp [h₀],hp,mul_ne_zero ha hn,?_⟩
  intro q hq h hu hq' α hα x
  have ho : (α⁻¹).Odd := ((α⁻¹).even_or_odd).resolve_left (inverse_odd hα)
  obtain ⟨ω,F,hω,hF⟩ := he q α⁻¹ h hq'.one_lt hu (odd_primitive hq' hα).inv ho
  rw [inv_inv] at hF
  have hs := hF.summation (arch_strip _)
    (by simp [tw]) (by simp [tw,h₀]) (five_sum ht _ (by norm_num))
    ((hg.twist _).sum (by norm_num)) x 0
  rw [neg_zero] at hs
  have eq (θ : DirichletCharacter ℂ q) (v : ℕ → ℂ) (H : ℂ → ℂ) (y : ℝ) :
      spectrum q θ (fun n => v n * sample H y 0 n) = sumAt H (tw θ v) y 0 := by
    exact tsum_congr fun n => (mul_assoc ..).symm
  unfold test direct
  rw [eq,eq,hs]
  rw [show tw α (A • g) = A • tw α g by funext n; simp [tw,mul_left_comm],Residual.scale_sum,
    norm_mul,norm_mul,hω,show ‖A‖ = charge (base^3) 1 by
      rw [show A = (↑(charge (base^3) 1):ℂ) from rfl,norm_real,Real.norm_of_nonneg (charge_pos _).le]]
  rfl
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Tail
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
open MeasureTheory
variable (E : Signal u)
def reflected (x : ℝ) := test data.k E.g x
def longPart (q : ℕ) (x : ℝ) (n : ℕ) := if n ∈ shortSet q then 0 else reflected E x n
lemma reflected_sum (x : ℝ) : Summable (reflected E x) :=
  sumAt_summable (arch_strip _) E.zero (E.tiny.sum (by norm_num)) x 0
theorem long_sum (q : ℕ) (x : ℝ) : Summable (longPart E q x) := by
  apply Summable.of_norm_bounded (reflected_sum E x).norm
  intro n
  rw [longPart]; split
  · exact norm_zero.trans_le (norm_nonneg _)
  exact le_rfl
def budget (y : ℝ) (n : ℕ) := ∫ u : ℝ, ‖item (arch data.k) E.g y 0 n u‖
theorem budget_sum (y : ℝ) : Summable (budget E y) :=
  item_summable (arch_strip _) (E.tiny.sum (by norm_num)) y 0
theorem reflected_bound {x y : ℝ} (h : x ≤ y) (n : ℕ) :
    ‖reflected E x n‖ ≤ budget E y n := by
  rw [reflected,test,← item_integral (arch_strip _) E.zero]
  apply norm_integral_le_of_norm_le (item_int (arch_strip _) E.zero y 0 n).norm
  exact .of_forall fun t => by
    simp only [item_norm,Smoothed.packet,norm_mul,bump_norm,line_re,one_mul]
    have := gauss_pos t
    simp only [Smoothed.line_im]
    gcongr
def longEnergy (q : ℕ) [NeZero q] (x : ℝ) :=
  ∑ χ : DirichletCharacter ℂ q, ‖spectrum q χ (longPart E q x)‖^2
variable [NeZero q]
theorem tail_norm (hq : 2*N < q) (hx : x ≤ y) (χ : DirichletCharacter ℂ q) :
    ‖spectrum q χ (longPart E q x)‖ ≤ ∑' n : ℕ, budget E y (n+N) := by
  have hs := marked_sum χ (long_sum E q x)
  have he : (∑ n ∈ range N, χ n * longPart E q x n) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · simp [longPart,reflected,test,E.zero]
    have hi : n ∈ shortSet q := mem_short.mpr ⟨hp,by have := mem_range.mp hn; omega⟩
    rw [longPart,ite_eq_left hi,mul_zero]
  rw [Quartic.spectrum,← hs.sum_add_tsum_nat_add N,he,zero_add]
  have ht := ((summable_nat_add_iff N).mpr hs).norm
  apply (norm_tsum_le_tsum_norm ht).trans
  apply ht.tsum_le_tsum _ ((summable_nat_add_iff N).mpr (budget_sum E y))
  intro n
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  apply le_trans _ (reflected_bound E hx _)
  rw [longPart]
  split
  · exact norm_zero.trans_le (norm_nonneg _)
  exact le_rfl
theorem tail_energy (y : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ q : ℕ, ∀ [NeZero q], 2*N < q → ∀ x, x ≤ y →
      longEnergy E q x ≤ q * (c/32) := by
  have ht := (tendsto_sum_nat_add (budget E y)).pow 2
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds
    (show (0:ℝ)^2 < c/32 by simp;positivity))).exists
  refine ⟨N,fun q _ hq x hx => ?_⟩
  rw [longEnergy]
  apply (sum_le_sum (s:=univ) (fun χ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (tail_norm E hq hx χ) 2).trans hN.le)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Odd
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
open MeasureTheory
variable (E : Signal u)
variable [NeZero q]
theorem odd_energy (hq : q.Prime) (h : q.Coprime (modulus base))
    (hu : ZMod.unitOfCoprime q h = u) (x : ℝ) :
    (∑ χ ∈ odds q, ‖spectrum q χ (reflected E (band base q x))‖^2) ≤
      Quartic.Sieve.energy q (direct x) := by
  rw [Quartic.Sieve.energy_eq]
  apply sum_le_sum_of_injOn (fun χ => χ⁻¹) (Equiv.inv _).injective.injOn
  · intro χ hh
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_univ _,(odd_primitive hq hψ).inv⟩
  · intro χ hh
    exact (congrArg (fun z : ℝ => z^2) (E.seen q h hu hq χ hh x)).le
  exact fun _ _ _ => sq_nonneg _
omit [NeZero q] in
theorem short_eq (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ n ∈ shortSet q, χ n * reflected E x n) =
      spectrum q χ (reflected E x) - spectrum q χ (longPart E q x) := by
  have hs (f : ℕ → ℂ) (hf : Summable f) : Summable (fun n : ℕ => χ n * f n) := by
    apply Summable.of_norm_bounded hf.norm
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [Quartic.spectrum,Quartic.spectrum,← (hs _ (reflected_sum E x)).tsum_sub (hs _ (long_sum E q x))]
  symm
  rw [tsum_eq_sum (s:=shortSet q)]
  · exact sum_congr rfl fun _ hn => by rw [longPart,ite_eq_left hn,mul_zero,sub_zero]
  exact fun _ hn => by rw [longPart,ite_eq_right hn,sub_self]
theorem short_bound (hq : q.Prime) (h : q.Coprime (modulus base))
    (hu : ZMod.unitOfCoprime q h = u) (x : ℝ) :
    (q.totient:ℝ)/2 * (∑ n ∈ shortSet q, ‖reflected E (band base q x) n‖^2) ≤
      2 * Quartic.Sieve.energy q (direct x) + 2 * longEnergy E q (band base q x) := by
  rw [← odd_square hq]
  simp_rw [short_eq]
  have hl' (y : ℝ) : (∑ χ ∈ odds q, ‖spectrum q χ (longPart E q y)‖^2) ≤ longEnergy E q y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (odd_energy E hq h hu x) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hl' _) (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro χ _
  have he (a b : ℂ) : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  exact he _ _
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Lower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
open MeasureTheory
variable (E : Signal u)
open Quartic.Sieve (energy energy_nn energy_sum)
open Quartic.Rise (levels levels_prop levels_sub levels_lower)
variable {d r : ℝ}
def Window (k : ℕ) (y d c : ℝ) :=
  ∀ z : ℝ, y-5*d ≤ z → z ≤ y → c ≤ ‖oddKernel k z‖^2
def amount (c : ℝ) := ‖E.g E.m * raw E.m‖^2 * c
lemma amount_pos (hc : 0 < c) : 0 < amount E c := by
  have hn := E.ne
  have hm : raw E.m ≠ 0 := Complex.exp_ne_zero _
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hn hm))) hc
lemma amount_le (hw : Window data.k y d c) (hx : y-5*d ≤ x-Real.log E.m)
    (hx' : x-Real.log E.m ≤ y) : amount E c ≤ ‖reflected E x E.m‖^2 := by
  rw [amount]
  conv_rhs => rw [reflected,test,sample,← mul_assoc,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (hw _ hx hx') (sq_nonneg _)
def adjust (y : ℝ) := offset base - Real.log E.m - y
theorem lower (hc : 0 < c) (hw : Window data.k y d c) :
    ∃ N : ℕ, ∀ (r : ℝ) (q : ℕ), q ∈ levels r d → N < q →
      ∀ (h : q.Coprime (modulus base)), ZMod.unitOfCoprime q h = u →
        amount E c/16*q ≤ Quartic.Sieve.energy q (direct (5*r+adjust E y)) := by
  have ha := amount_pos E hc
  obtain ⟨N,hN⟩ := tail_energy E (y+Real.log E.m) ha
  refine ⟨2*N+2*E.m,fun r q hq hq' h hu => ?_⟩
  obtain ⟨hp,h₁,h₂⟩ := levels_prop hq
  let _ : NeZero q := ⟨hp.ne_zero⟩
  have hi : E.m ∈ shortSet q := mem_short.mpr ⟨E.pos,by omega⟩
  let x := 5*r+adjust E y
  have hx : band base q x ≤ y + Real.log E.m := by unfold band x adjust;linarith
  have hm : amount E c ≤ ∑ n ∈ shortSet q, ‖reflected E (band base q x) n‖^2 := by
    apply le_trans _ (single_le_sum (f:=fun n => ‖reflected E (band base q x) n‖^2)
      (fun _ _ => sq_nonneg _) hi)
    exact amount_le E hw (by unfold band x adjust;linarith) (by linarith)
  have hp' : (q:ℝ)/4 ≤ (q.totient:ℝ)/2 := by
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    linarith [show (2:ℝ) ≤ q by exact_mod_cast hp.two_le]
  have he := (mul_le_mul hp' hm ha.le (by positivity)).trans (short_bound E hp h hu x)
  nlinarith only [he,hN q (by omega) _ hx,show 0 ≤ amount E c*(q:ℝ) by positivity]
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic (norm_raw tauD_nn)
open Quartic.Band (phase phase_norm decay decayCost decay_nn decay_sum decayCost_nn)
open Quartic.Sieve (energy_sum)
open SecondLog (cut)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Complex
def constant (n : ℕ) := five n * raw n * mass
theorem direct_eq (x : ℝ) (n : ℕ) :
    direct x n = constant n * phase (x-Real.log n) 0 := by
  rw [direct,sample_one,constant,phase,gauss,wave,exp_add,ofReal_exp]
  push_cast
  ring
variable {ε : ℝ}
theorem constant_price (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖constant n‖ ≤ C * Real.exp ((ε-1/2)*Real.log n) := by
  obtain ⟨D,hD,hf⟩ := Quartic.div_price (by positivity : 0 < ε/6)
  refine ⟨D^6*‖(mass:ℂ)‖,by positivity,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by positivity
  rw [constant,norm_mul,norm_mul,norm_raw hn]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((five_bound n).trans (pow_le_pow_left₀ (tauD_nn _) (hf n) 6))
    (by positivity)) (by positivity)).trans_eq
  rw [mul_pow,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_nat_mul,
    mul_assoc (D^6),← Real.exp_add]
  push_cast
  rw [show 6*(Real.log n * (ε/6)) + Real.log n * (-(1/2)) = (ε-1/2)*Real.log n by ring]
  ring
theorem direct_price (hε : 0 < ε) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ n : ℕ, 0 < n →
      ‖direct x n‖ ≤ C * Real.exp (σ*x) * (n:ℝ)^(ε-1/2-σ) := by
  obtain ⟨D,hD,h⟩ := constant_price hε
  refine ⟨D*Real.exp (σ^2/2),by positivity,fun x n hn => ?_⟩
  rw [direct_eq,norm_mul,phase_norm]
  apply (mul_le_mul_of_nonneg_right (h n hn) (by positivity)).trans
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  simp only [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [Real.exp_le_exp]
  linarith [sq_nonneg (x-Real.log n+σ)]
theorem direct_square (x : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖direct x n‖^2 = ‖five n‖^2 * mass^2 * Real.exp (-Real.log n - (x-Real.log n)^2) := by
  rw [direct_eq,constant,norm_mul,norm_mul,norm_mul,phase_norm,norm_raw hn,norm_real,
    Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs,Real.rpow_def_of_pos (by positivity),
    ← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_sub]
  push_cast
  rw [show 2 * (Real.log n * -(1/2)) = -Real.log n by ring,
    show 2*(-(x-Real.log n)^2/2) = -((x-Real.log n)^2) by ring,Real.exp_neg ((x-Real.log n)^2)]
  ring
def gain := 1-cut
theorem weighted_direct (x : ℝ) (n : ℕ) :
    Real.exp (gain*x) * ‖direct x n‖^2 ≤ mass^2 * Real.exp (gain^2/4) * fee n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [direct]
  rw [direct_square x hn,fee,Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  have he : Real.exp (gain*x) * Real.exp (-Real.log n-(x-Real.log n)^2) ≤
      Real.exp (gain^2/4) * Real.exp (Real.log n*(-cut)) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold gain
    linarith only [sq_nonneg (x-Real.log n-(1-cut)/2)]
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖five n‖^2*mass^2)).trans_eq
  ring
theorem prefix_upper (hz : Summable fee) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ N : ℕ,
      ∑ n ∈ range N, ‖direct x n‖^2 ≤ C * Real.exp (-gain*x) := by
  have hm : 0 ≤ ∑' n, fee n := tsum_nonneg fee_nn
  refine ⟨mass^2 * Real.exp (gain^2/4) * ∑' n, fee n,by positivity,fun x N => ?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _),mul_sum]
  apply (sum_le_sum (fun n _ => weighted_direct x n)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hz.sum_le_tsum _ (fun _ _ => fee_nn _))
    (by positivity)
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Sieve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic (norm_raw tauD_nn)
open Quartic.Band (phase phase_norm decay decayCost decay_nn decay_sum decayCost_nn)
open Quartic.Sieve (energy_sum)
open SecondLog (cut)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {ε : ℝ}
theorem saved_truncate (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ N : ℕ, Real.exp ((1+ε)*x) ≤ N →
      ∑' n : ℕ, ‖direct x (n+N)‖ ≤ C * Real.exp (-x/2) := by
  obtain ⟨D,hD,h⟩ := direct_price (by norm_num : (0:ℝ) < 1/2) (2+2/ε)
  have h₀ : 0 < (1/2:ℝ) := by norm_num
  refine ⟨D * decayCost (1/2),mul_nonneg hD (decayCost_nn _),fun x hx N hN => ?_⟩
  let b := D * Real.exp (-x/2)
  have hb (n : ℕ) : ‖direct x (n+N)‖ ≤ b * decay (1/2) (n+N) := by
    have hn := hN.trans (Nat.cast_le.mpr (Nat.le_add_left N n))
    have hp := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hn)
    apply (h x _ hp).trans
    rw [sub_self,zero_sub,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (Quartic.Rise.truncate_point he hx hn) hD).trans_eq
    unfold b; ring
  have hs := (decay_sum h₀).mul_left b
  apply (((summable_nat_add_iff N).mpr (direct_summable x).norm).tsum_le_tsum hb
    ((summable_nat_add_iff N).mpr hs)).trans
  apply (tsum_comp_le_tsum_of_inj hs (fun n => mul_nonneg
    (by unfold b; positivity) (decay_nn _ _))
      (show Function.Injective (fun n : ℕ => n+N) from fun _ _ h => Nat.add_right_cancel h)).trans_eq
  rw [tsum_mul_left]
  unfold b decayCost
  ring
theorem sieve (hz : Summable fee) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ Y : ℕ, (Y:ℝ)^2 ≤ Real.exp x →
      (∑ q ∈ Icc 1 Y, Quartic.Sieve.energy q (direct x)) ≤ C * Real.exp ((79/200)*x) := by
  obtain ⟨A,ha,hA⟩ := prefix_upper hz
  obtain ⟨B,hb,hB⟩ := saved_truncate (by positivity : (0:ℝ) < 1/200)
  refine ⟨6*A+2*B^2,by positivity,fun x hx Y hY => ?_⟩
  rcases Nat.eq_zero_or_pos Y with rfl|hy
  · rw [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),sum_empty]
    positivity
  let U := Real.exp ((1+1/200)*x)
  let N := ⌈U⌉₊
  have hu : Real.exp x ≤ U := Real.exp_le_exp.mpr (by nlinarith)
  have hu' := (Real.one_le_exp hx).trans hu
  have hn : (N:ℝ)+Y^2 ≤ 3*U := by
    have hn' : (N:ℝ) < U+1 := Nat.ceil_lt_add_one (zero_le_one.trans hu')
    linarith
  apply (energy_sum Y hy (direct_summable x) (hB x hx N (Nat.le_ceil _))).trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
      (hA x N) (sum_nonneg (fun _ _ => by positivity)) (by unfold U; positivity)).trans_eq
    rw [show 2*(3*U)*(A*Real.exp (-gain*x)) = 6*A*(U*Real.exp (-gain*x)) by ring]
    unfold U
    rw [← Real.exp_add,show (1+1/200)*x+-gain*x = (79/200)*x by unfold gain cut; ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg _)).trans
  rw [mul_pow,← Real.exp_nat_mul,show 2*Real.exp x*(B^2*Real.exp ((↑(2:ℕ):ℝ)*(-x/2))) =
      2*B^2 * (Real.exp x * Real.exp ((↑(2:ℕ):ℝ)*(-x/2))) by ring,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  nlinarith
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Portion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
open MeasureTheory
variable (E : Signal u)
open Quartic.Sieve (energy energy_nn energy_sum)
open Quartic.Rise (levels levels_prop levels_sub levels_lower)
variable {d r : ℝ}
def portion {B : ℕ} (v : Class B) (q : ℕ) : ℝ :=
  if (q:ZMod (modulus B)) = v then q else 0
lemma class_sum {B : ℕ} [NeZero B] (h : q.Coprime (modulus B)) :
    (∑ v : Class B, portion v q) = (q:ℝ) := by
  let v : Class B := ZMod.unitOfCoprime q h
  rw [sum_eq_single_of_mem v (mem_univ v)]
  · rw [portion,ite_eq_left (by rfl : (q:ZMod (modulus B)) = v)]
  intro w _ hw
  rw [portion,ite_eq_right (fun he => hw (Units.ext he.symm))]
lemma large (N : ℕ) (d : ℝ) : ∀ᶠ r : ℝ in atTop, ∀ q ∈ levels r d, N < q := by
  filter_upwards [eventually_ge_atTop (Real.log (N+1:ℝ)+d)] with r hr q hq
  obtain ⟨hp,hl,_⟩ := levels_prop hq
  have hl' := Real.exp_lt_exp.mpr hl
  rw [Real.exp_log (by exact_mod_cast hp.pos : (0:ℝ)<q)] at hl'
  have hv : (N:ℝ)+1 ≤ Real.exp (r-d) := (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  exact_mod_cast (show (N:ℝ) < q by linarith)
include E in
theorem portion_bound (hc : 0 < c) (hw : Window data.k y d c) (hs : Summable fee) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      ∑ q ∈ levels r d, portion u q ≤ C * Real.exp ((79/40)*r) := by
  obtain ⟨A,ha,hA⟩ := sieve hs
  obtain ⟨N,hN⟩ := lower E hc hw
  have he := amount_pos E hc
  let t := adjust E y
  refine ⟨A * Real.exp ((79/200)*t) / (amount E c/16),?_⟩
  filter_upwards [large N d,eventually_ge_atTop (0:ℝ),eventually_ge_atTop (-t)] with r hr hr₀ ht
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),mul_sum]
  have hx : r+r ≤ 5*r+t := by linarith
  have hv : (⌊Real.exp r⌋₊:ℝ)^2 ≤ Real.exp (5*r+t) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos r).le) 2).trans
    rw [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr hx
  have hg := hA _ (by linarith : 0 ≤ 5*r+t) _ hv
  rw [mul_assoc A,← Real.exp_add,show (79/200)*t+79/40*r = 79/200*(5*r+t) by ring]
  apply le_trans _ hg
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (levels_sub r d)
    (fun _ _ _ => energy_nn _ _))
  refine sum_le_sum fun q hq => ?_
  rw [portion]
  split
  next hh =>
    have h : q.Coprime (modulus base) := (ZMod.isUnit_iff_coprime _ _).mp (hh.symm ▸ u.isUnit)
    exact hN r q hq (hr q hq) h (Units.ext hh)
  rw [mul_zero]
  exact energy_nn _ _
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Contradiction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (Tiny)
open Rankin (tw)
variable {a₀ a₁ b₀ b₁ : ℕ → ℂ} {H G F J : ℂ → ℂ} {u₀ u₁ : ℂ} {d₀ d₁ : ℝ}
open DirichletCharacter OGP
open General (combine_nat Enabled width width_pos)
open Residual (input reduced remove archChoice cost multiplier mult_norm charge)
open scoped ArithmeticFunction.Moebius
variable {B M K : ℕ} {g f : ℕ → ℂ} {α : DirichletCharacter ℂ Q}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open SecondLog (Trivial level_dvd)
open Quartic (spectrum marked_sum)
open Quartic.Rise (shortSet mem_short odds odd_square odd_primitive inverse_odd)
variable {u : Class base} {x y c l t : ℝ}
open MeasureTheory
variable (E : Signal u)
open Quartic.Sieve (energy energy_nn energy_sum)
open Quartic.Rise (levels levels_prop levels_sub levels_lower)
variable {d r : ℝ}
theorem total_upper (ht : Trivial) (hc : 0 < c) (hw : Window data.k y d c) (hs : Summable fee) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
      ∑ q ∈ levels r d, (q:ℝ) ≤ C * Real.exp ((79/40)*r) := by
  have h (v : Class base) := portion_bound (Classical.choice (realized ht v)) hc hw hs
  choose A hA using h
  refine ⟨∑ v, A v,?_⟩
  filter_upwards [(eventually_all_finset univ).mpr (fun v _ => hA v),
    large (modulus base) d] with r hr hu
  have he (q : ℕ) (hq : q ∈ levels r d) :
      (q:ℝ) = ∑ v : Class base, portion v q := by
    have hh := (levels_prop hq).1
    exact (class_sum (B:=base) (hh.coprime_iff_not_dvd.mpr
      (fun e => (hu q hq).not_ge (Nat.le_of_dvd (NeZero.pos _) e)))).symm
  rw [sum_congr rfl he,sum_comm,sum_mul]
  exact sum_le_sum hr
theorem not_summable (ht : Trivial) : ¬ Summable fee := by
  intro hs
  obtain ⟨y,d,b,hd,hb,hw⟩ := odd_window data.k
  obtain ⟨A,hA⟩ := total_upper ht hb (show Window data.k y d b from hw) hs
  obtain ⟨a,ha,h⟩ := levels_lower hd (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨r,hr,hl,hu⟩ := (hA.and (h.and (eventually_ge_atTop ((200/3)*(A/a+d))))).exists
  have he : a * Real.exp ((1-1/100)*r) * Real.exp (r-d) ≤ A * Real.exp (79/40*r) := by
    apply le_trans _ hr
    apply le_trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos (r-d)).le)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hp,hq',_⟩ := levels_prop hq
    exact le_of_lt ((Real.exp_lt_exp.mpr hq').trans_eq
      (Real.exp_log (Nat.cast_pos.mpr hp.pos)))
  rw [mul_assoc,← Real.exp_add] at he
  have hh : Real.exp ((1-1/100)*r + (r-d) - 79/40*r) ≤ A/a := by
    rw [Real.exp_sub,le_div_iff₀' ha,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    exact he
  linarith [Real.add_one_le_exp ((1-1/100)*r + (r-d) - 79/40*r)]
theorem not_thin (hd : SecondLog.Wide) (ht : Trivial) {h : ℕ} (hk : data.k = 2*h)
    {σ : ℝ} (h₁ : 1/2 < σ) (h₂ : σ < 1) : ¬SecondLog.Thin σ :=
  fun hs => not_summable ht (fee_sum ht (SecondLog.push_left hd ht hk hs h₁ h₂))
end GLPrime.Eisen.Higher.Five
end
end

-- Five.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DirichletCharacter
open Mixed (realAt defect)
open HolShift (HasCM)
open SecondLog (Thin Wide Trivial value linear linear_at linear_zero single_prime)
open Voronoi hiding normalized
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {ξ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {f : ℕ → ℂ} {δ : ℝ}
lemma enlarged_one (h : realAt ξ ψ) : General.enlarged ξ ψ = 1 := by
  have hd : N*q ∣ N*q^2 := Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hh := congrArg (changeLevel hd) (show General.combine (ξ,ψ^2) = 1 from h)
  rw [General.combine,map_mul,← changeLevel_trans,← changeLevel_trans,map_pow,map_one] at hh
  exact hh
lemma twist_noncm (hq : 0 < q) (hn : ¬HasCM f) : ¬HasCM (DM.twist f ψ) := by
  rintro ⟨s,h₁,φ,h₂,h₃,m,hm⟩
  refine hn ⟨s,h₁,φ,h₂,h₃,q+1+m,?_⟩
  intro p hp hpr
  have he := hm p (by omega) hpr
  have hu : p.Coprime q := hpr.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hq h;omega)
  have hv : ψ p ≠ 0 := MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime ..).mpr hu)
  rw [DM.twist,mul_right_comm] at he
  exact mul_right_cancel₀ hv he
lemma twist_trivial [NeZero q] (hf : Form N k ξ f) (hp : realAt ξ ψ) :
    Form (N*q^2) k (1:DirichletCharacter ℂ (N*q^2)) (DM.twist f ψ) := by
  simpa only [enlarged_one hp] using General.twist_form ψ hf
lemma depleted_trivial [NeZero P] (hf : Form N k (1:DirichletCharacter ℂ N) f) :
    Form (N*P^2) k 1 (DM.Exclude.remove P f) := by
  simpa only [DM.Exclude.neu,map_one] using DM.Exclude.form (q:=P) hf
lemma pulled (ht : Trivial) (hk : data.k = k)
    (he : data.c = DM.Exclude.remove P (DM.twist f ψ))
    (hN : 0 < N) (hq : 0 < q) (hP : 0 < P)
    (hs : Summable (fun n : ℕ => defect N k f ψ n * (n:ℝ)^(-(1-δ)))) :
    Thin (1-δ) := by
  apply hs.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop N,eventually_gt_atTop q,eventually_gt_atTop P,
    eventually_gt_atTop base] with n hn hq' hp hb
  by_cases h : n.Prime
  · have h₁ : ¬n ∣ N := fun g => hn.not_ge (Nat.le_of_dvd hN g)
    have h₂ : ¬n ∣ q := fun g => hq'.not_ge (Nat.le_of_dvd hq g)
    have h₃ := h.coprime_iff_not_dvd.mpr (show ¬ n ∣ P from fun g => hp.not_ge (Nat.le_of_dvd hP g))
    have h₄ := h.coprime_iff_not_dvd.mpr (show ¬ n ∣ base from fun g => hb.not_ge (Nat.le_of_dvd base_pos g))
    have hu := (ZMod.isUnit_iff_coprime ..).mpr (h.coprime_iff_not_dvd.mpr h₂)
    have hx : value n = normalized k f n * ψ n := by
      rw [value,hk,he,normalized,DM.Exclude.value _ h₃,DM.twist,normalized,mul_div_right_comm]
    have hy : wt data.k data.c n = wt k f n := by
      change ‖value n‖^2 = _
      rw [hx,norm_mul,show ‖ψ n‖ = 1 from ψ.unit_norm_eq_one hu.unit,mul_one]
      rfl
    rw [defect,ite_eq_left ⟨h,h₁,h₂⟩,linear_at ht h h₄,single_prime h h₄,Complex.ofReal_re,
      hx,hy,← add_sub_assoc]
  simp [defect,h,linear_zero h]
end GLPrime.Eisen.Higher.Five
end
end

-- Five.All
section
namespace GLPrime.BaseFiveAll
noncomputable abbrev EvenBase (v : ℕ) := Even v
alias two_mulBase := two_mul
end GLPrime.BaseFiveAll
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Five
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP DirichletCharacter
open Mixed (realAt defect)
open HolShift (HasCM)
open SecondLog (Thin Wide Trivial value linear linear_at linear_zero single_prime)
open Voronoi hiding normalized
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {ξ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {f : ℕ → ℂ} {δ : ℝ}
lemma wide_setting (D : Quartic.Datum) : ∃ ℒ : Setting D, @Wide D ℒ := by
  obtain ⟨T,hT⟩ := exists_nat_gt ((4*8192:ℝ)^4)
  have hh : 0 < D.L := D.form.level
  refine ⟨⟨16*D.L^2*T.factorial,mul_pos (by positivity) (Nat.factorial_pos _),dvd_mul_right _ _⟩,?_⟩
  intro p hp hl
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (Nat.cast_lt.mp (hl.trans hT)).le) _
theorem unconcentrated (hf : Form N k ξ f) (hn : ¬HasCM f) : Mixed.Unconcentrated ξ k f := by
  intro q hq _ ψ hp δ hd hu hs
  let _ : NeZero q := ⟨hq.ne'⟩
  have h₁ := twist_trivial hf hp
  have h₂ := twist_noncm (ψ:=ψ) hq hn
  obtain ⟨P,hP,_,_,D,hL,hk,hc⟩ := Quartic.datum_exists h₁ h₂
  let _ : NeZero P := ⟨hP.ne'⟩
  obtain ⟨inst,hw⟩ := wide_setting D
  let _ : Setting D := inst
  have ht : Trivial (Δ₀:=D) := by
    change Form D.L D.k (1:DirichletCharacter ℂ D.L) D.c
    rw [hL,hk,hc]
    exact depleted_trivial h₁
  have hev : GLPrime.BaseFiveAll.EvenBase k := Nat.not_odd_iff_even.mp (fun h => Mixed.odd_not_real hf h ψ hp)
  obtain ⟨h,he⟩ := hev
  have he' : data.k = 2*h := hk.trans (he.trans (GLPrime.BaseFiveAll.two_mulBase h).symm)
  exact (not_thin hw ht he' (by linarith : 1/2 < 1-δ) (by linarith))
    (pulled ht hk hc hf.level hq hP hs)
theorem cubic (hf : Form N k ξ f) (hn : ¬HasCM f) : Mixed.RegularTwists ξ k f :=
  Mixed.full_cubic hf hn (unconcentrated hf hn)
end GLPrime.Eisen.Higher.Five
end
end

end Ogp01AnglesTypicalProof
