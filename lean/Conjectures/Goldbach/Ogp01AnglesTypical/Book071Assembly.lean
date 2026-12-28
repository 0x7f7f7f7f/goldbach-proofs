import Conjectures.Goldbach.Ogp01AnglesTypical.Book021Fold
import Conjectures.Goldbach.Ogp01AnglesTypical.Book070TransformR
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Assembly.Price
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
def waveMass (ℓ : ℤ) := 1 / (ℓ:ℝ)^2
lemma waveMass_nonneg (ℓ : ℤ) : 0 ≤ waveMass ℓ := by unfold waveMass;positivity
lemma waveMass_sum : Summable waveMass := by
  exact Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))
lemma tower_y (hy : 0 < y) : y ≤ tower y := by unfold tower;linarith [inv_pos.mpr hy]
lemma tower_inv (hy : 0 < y) : y⁻¹ ≤ tower y := by unfold tower;linarith
lemma tower_sqrt (hy : 0 < y) : Real.sqrt y ≤ tower y := by
  have ht := tower_one hy
  nlinarith [Real.sq_sqrt hy.le,tower_y hy,Real.sqrt_nonneg y]
lemma freq_height (hy : 0 < y) (ℓ : ℤ) : Frequency ℓ.natAbs ((ℓ:ℝ)*y) y := by
  simp [Frequency,abs_mul,abs_of_pos hy]
lemma spread_bound (hl : 0 < L) (hy : 0 < y) (he : Frequency L T y) :
    Trace.spread T ≤ (L:ℝ)*tower y := by
  have hn : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hi : (L:ℝ)⁻¹ ≤ L := (inv_le_one_of_one_le₀ hn).trans hn
  rw [Trace.spread,show |T|=L*y from he,mul_inv,tower,mul_add,mul_add,mul_one]
  exact add_le_add (add_le_add_left hn _) (mul_le_mul_of_nonneg_right hi (by positivity))
lemma exp_save (hy : 0 < y) (X : ℝ) (hx : 0 < X) (k : ℕ) :
    X^k * Real.exp (-(X*y)) ≤ ((k+2).factorial:ℝ) * tower y^(k+2) * (1 / X^2) := by
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < (k+2).factorial)).mp
    (Real.pow_div_factorial_le_exp (X*y) (by positivity) (k+2))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hy.le) (tower_inv hy) (k+2))
      (Nat.cast_nonneg ((k+2).factorial))) (by positivity))
  rw [mul_pow,pow_add X] at hh
  rw [Real.exp_neg,inv_pow]
  field_simp
  linarith
def degree (h j : ℕ) := h+50+1+(j+(h+50)+2)
def cost (h j : ℕ) : ℝ := (j+(h+50)+2).factorial
lemma price_bound (h j : ℕ) (hl : ℓ ≠ 0) (hy : 0 < y) :
    Spectrum.price h j ℓ.natAbs y (ℓ*y) ≤ cost h j * tower y^(degree h j) * waveMass ℓ := by
  have he := freq_height hy ℓ
  have hn := Int.natAbs_pos.mpr hl
  have hl' : 0 < (ℓ.natAbs:ℝ) := by positivity
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Trace.spread_pos (ℓ*y)).le (spread_bound hn hy he) (h+50))
    (Quartic.Band.tail_nn (ℓ*y))) (mul_nonneg (pow_nonneg hl'.le j) (Real.sqrt_nonneg y))
  unfold Spectrum.price Trace.decayCost
  apply hv.trans
  rw [mul_pow,Quartic.Band.tail,show |(ℓ:ℝ)*y|=ℓ.natAbs*y from he]
  have ht := mul_le_mul (tower_sqrt hy) (exp_save hy (ℓ.natAbs:ℝ) hl' (j+(h+50)))
    (by positivity) (tower_pos hy).le
  have hw : waveMass ℓ = 1 / (ℓ.natAbs:ℝ)^2 := by simp [waveMass]
  rw [cost,degree,hw]
  convert mul_le_mul_of_nonneg_left ht (pow_nonneg (tower_pos hy).le (h+50)) using 1 <;> ring
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Coefficients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
structure Coefficients (h j : ℕ) (B : ℝ → ℝ) (F : ℝ → ℤ → ℂ → ℂ) : Prop where
  nn : ∀ S, 0 ≤ B S
  value : ∀ {y}, 0 < y → ∀ ℓ : ℤ, Extension (full h ℓ.natAbs y (ℓ*y)) (F y ℓ)
  bound : ∀ {y}, 0 < y → ∀ ℓ : ℤ, ∀ {S s}, Region s → ‖s‖ ≤ S →
    ‖F y ℓ s‖ ≤ B S * tower y^j * waveMass ℓ
theorem exists_coefficients (hh : 0 < h) (hk : data.k = 2*h) :
    ∃ j B F, Coefficients h j B F := by
  obtain ⟨j,C,hC,hc⟩ := Spectrum.nonconstant hh hk
  have hk' : 0 ≤ cost h j := by unfold cost;positivity
  let B := fun S => C S * cost h j
  have hB : ∀ S, 0 ≤ B S := fun S => mul_nonneg (hC _) hk'
  have ht (y : ℝ) (hy : 0 < y) (ℓ : ℤ) : ∃ V : ℂ → ℂ,
      Extension (full h ℓ.natAbs y (ℓ*y)) V ∧ ∀ {S s}, Region s → ‖s‖ ≤ S →
      ‖V s‖ ≤ B S * tower y^(degree h j) * waveMass ℓ := by
    by_cases hl : ℓ = 0
    · subst ℓ
      refine ⟨_,Spectrum.zero_frequency hh hk _ _,fun {S s} _ _ => ?_⟩
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg (hB _) (pow_nonneg (tower_pos hy).le _)) (waveMass_nonneg _)
    obtain ⟨V,hV,hv⟩ := hc (Int.natAbs_pos.mpr hl) hy (freq_height hy ℓ)
    refine ⟨V,hV,fun {S s} hs hr => (hv hs hr).trans ?_⟩
    apply (mul_le_mul_of_nonneg_left (price_bound h j hl hy) (hC S)).trans_eq
    unfold B;ring
  choose! V hV hv using ht
  exact ⟨degree h j,B,V,hB,fun {_} => hV _,fun {_} => hv _⟩
def series (F : ℝ → ℤ → ℂ → ℂ) (s : ℂ) (y X : ℝ) :=
  ∑' ℓ : ℤ, F y ℓ s * Arch.wave ℓ X
def strip (S : ℝ) := {s : ℂ | Region s ∧ ‖s‖ < S}
lemma strip_open (S : ℝ) : IsOpen (strip S) := by
  have hu : IsOpen {s : ℂ | Region s} :=
    (isOpen_lt (continuous_const (y:=(3/8:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y:=(17/8:ℝ))))
  exact hu.inter (isOpen_lt continuous_norm continuous_const)
namespace Coefficients
variable (hf : Coefficients h j B F)
include hf
lemma summable (hs : Region s) (hy : 0 < y) : Summable (fun ℓ => F y ℓ s) :=
  Summable.of_norm_bounded (waveMass_sum.mul_left (B ‖s‖ * tower y ^ j))
    (fun ℓ => hf.bound hy ℓ hs le_rfl)
lemma series_sum (hs : Region s) (hy : 0 < y) (X : ℝ) :
    Summable (fun ℓ => F y ℓ s * Arch.wave ℓ X) :=
  Summable.of_norm_bounded (hf.summable hs hy).norm (fun ℓ => by rw [norm_mul,Arch.wave_norm,mul_one])
lemma series_bound (hs : Region s) (hr : ‖s‖ ≤ S) (hy : 0 < y) (X : ℝ) :
    ‖series F s y X‖ ≤ (B S * ∑' ℓ : ℤ, waveMass ℓ) * tower y^j := by
  apply (norm_tsum_le_tsum_norm (hf.series_sum hs hy X).norm).trans
  apply (((hf.series_sum hs hy X).norm).tsum_le_tsum _
    (waveMass_sum.mul_left (B S * tower y^j))).trans_eq
  · rw [tsum_mul_left];ring
  intro ℓ
  rw [norm_mul,Arch.wave_norm,mul_one]
  exact hf.bound hy _ hs hr
theorem series_diff (hs : Region s) (hy : 0 < y) (X : ℝ) :
    DifferentiableAt ℂ (fun z => series F z y X) s := by
  let S := ‖s‖ + 1
  have hd : DifferentiableOn ℂ (fun z => series F z y X) (strip S) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun ℓ z => F y ℓ z * Arch.wave ℓ X) (waveMass_sum.mul_left (B S * tower y^j))
      (fun ℓ z hz => (((hf.value hy ℓ).diff hz.1).mul_const _).differentiableWithinAt)
      (strip_open S) (fun ℓ z hz => ?_)
    rw [norm_mul,Arch.wave_norm,mul_one]
    exact hf.bound hy _ hz.1 hz.2.le
  exact hd.differentiableAt ((strip_open S).mem_nhds ⟨hs,by unfold S;linarith⟩)
end Coefficients
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
def decay (x : ℝ) := (1+x^2)⁻¹
lemma decay_pos (x : ℝ) : 0 < decay x := by unfold decay;positivity
lemma decay_int : Integrable decay := integrable_inv_one_add_sq
lemma decay_le (x : ℝ) : decay x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
lemma translate_decay (hy : 0 < y) (hv : 0 ≤ v) (hv' : v ≤ 1) (x : ℝ) :
    decay ((x+v)/y) ≤ (3+2*y^2) * decay x := by
  let u := (x+v)/y
  have hu : y*u = x+v := by unfold u;field_simp
  have hx : x^2 ≤ 2*(y*u)^2+2 := by
    rw [hu]
    nlinarith [sq_nonneg (x+v+v)]
  rw [mul_pow] at hx
  change (1+u^2)⁻¹ ≤ (3+2*y^2)*(1+x^2)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg y,sq_nonneg u]
lemma stem_decay (h : ℕ) (T t : ℝ) :
    ‖stem (2*h+6) 6 T t‖ = Real.exp (-((h:ℝ)+6)*Real.log (1+t^2)) := by
  rw [Trace.stem_norm,Real.rpow_def_of_pos (Trace.ray_pos _),← ray_norm,Real.log_pow]
  push_cast
  congr 1;ring
lemma rate_times (t X : ℝ) :
    (rate t).re * Real.exp (-X) =
    2*π * Real.exp (-X-Real.log (1+t^2)) := by
  rw [rate_re,Real.exp_sub,Real.exp_log (by positivity)];ring
lemma exp_price (h : ℕ) (hs : Initial σ) (v : ℝ) :
    Real.exp (((h:ℝ)+6+3/4-σ)*v) ≤ Trace.pulsePrice (h+7) * Real.exp (Real.exp v) := by
  have hl : 0 ≤ ((h:ℝ)+6+3/4-σ) := by linarith [Nat.cast_nonneg (α:=ℝ) h,hs.2]
  have hu : (h:ℝ)+6+3/4-σ ≤ (h+7:ℕ) := by push_cast;linarith [hs.1]
  have hp := Trace.exp_major hl hu (Real.exp_pos v)
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm v] at hp
  exact hp
lemma sheet_decay (h : ℕ) (hs : Initial σ) (T t X : ℝ) :
    ‖sheet (2*h+6) 6 T (h+6-σ) t X‖ ≤
      Trace.pulsePrice (h+7) * Real.exp (3/4*X) * decay t := by
  let v := -X-Real.log (1+t^2)
  have ht : 0 ≤ Real.log (1+t^2) := Real.log_nonneg (by nlinarith)
  rw [sheet,norm_mul,stem_decay,Trace.drop_norm,rate_times,
    show ((h:ℂ)+6-σ).re = h+6-σ by simp,← Real.exp_add,← Real.exp_add]
  have hd : decay t = Real.exp (-Real.log (1+t^2)) := by
    rw [Real.exp_neg,Real.exp_log (by positivity),decay]
  rw [hd,mul_assoc (Trace.pulsePrice _),← Real.exp_add]
  refine le_trans ?_ (show Real.exp (((h:ℝ)+6+3/4-σ)*v) *
      Real.exp (3/4*X+ -Real.log (1+t^2)-Real.exp v) ≤ _ from ?_)
  · rw [← Real.exp_add,Real.exp_le_exp]
    have h₁ := mul_nonneg (show 0 ≤ σ-7/4 by linarith [hs.1]) ht
    have h₂ := mul_nonneg (show 0 ≤ 2*π-1 by linarith [Real.pi_gt_three]) (Real.exp_pos v).le
    unfold v at *
    linarith
  apply (mul_le_mul_of_nonneg_right (exp_price h hs v) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add];ring_nf
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Physical
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
abbrev Indices := (ℕ × ℕ) × (ℕ × ℕ)
def parameter (q m : ℕ) (y : ℝ) := 2*Real.log q + Real.log y - Real.log m
def coeff (d q a m : ℕ) (σ : ℝ) :=
  LSeries.term (fun _ => 1) (2*σ) (d*q) * (Weyl.coeff d m * phase q m (rep q a))
def atom (h : ℕ) (σ y : ℝ) (q a d m : ℕ) (x : ℝ) :=
  coeff d q a m σ * sheet (2*h+6) 6 0 (h+6-σ) ((x+(a:ℝ)/q)/y) (parameter q m y)
def allowed (q a : ℕ) := base^2 ∣ q ∧ a ∈ units q
def term (h : ℕ) (σ y : ℝ) (p : Indices) (x : ℝ) :=
  if allowed p.1.1 p.1.2 then atom h σ y p.1.1 p.1.2 p.2.1 p.2.2 x else 0
def aggregate (h : ℕ) (σ y x : ℝ) := ∑' p, term h σ y p x
lemma term_meas (h : ℕ) (σ : ℝ) (p : Indices) :
    Measurable (fun z : ℝ × ℝ => term h σ z.1 p z.2) := by
  rcases p with ⟨⟨q,a⟩,d,m⟩
  simp only [term]
  split
  · have hr : Measurable (fun z : ℝ × ℝ => ((z.2+(a:ℝ)/q)/z.1,parameter q m z.1)) := by
      unfold parameter;fun_prop
    have he := (Trace.sheet_cont (2*h+6) 6 0 ((h:ℂ)+6-σ)).measurable.comp hr
    simp only [Function.comp_def,Function.uncurry] at he
    unfold atom
    exact (measurable_const (a:=coeff d q a m σ)).mul he
  exact measurable_const
lemma term_horizontal (h : ℕ) (σ : ℝ) (y : ℝ) (p : Indices) :
    Continuous (term h σ y p) := by
  rcases p with ⟨⟨q,a⟩,d,m⟩
  unfold term
  split
  · have hr : Continuous (fun x : ℝ => ((x+(a:ℝ)/q)/y,parameter q m y)) := by fun_prop
    have he := (Trace.sheet_cont (2*h+6) 6 0 ((h:ℂ)+6-σ)).comp hr
    simp only [Function.comp_def,Function.uncurry] at he
    unfold atom
    exact continuous_const.mul he
  exact continuous_const
def modPrice (p : ℕ × ℕ) := if p.2 ∈ range p.1 then fade (5/2) p.1 else 0
def factorPrice (p : ℕ × ℕ) := fade 3 p.1 * fade (9/8) p.2
def indexPrice (p : Indices) := modPrice p.1 * factorPrice p.2
lemma mod_nn (p : ℕ × ℕ) : 0 ≤ modPrice p := by
  unfold modPrice;split
  · exact fade_nn ..
  exact le_rfl
lemma factor_nn (p : ℕ × ℕ) : 0 ≤ factorPrice p :=
  mul_nonneg (fade_nn ..) (fade_nn ..)
lemma index_nn (p : Indices) : 0 ≤ indexPrice p :=
  mul_nonneg (mod_nn _) (factor_nn _)
lemma mod_sum : Summable modPrice := by
  apply (summable_prod_of_nonneg mod_nn).mpr
  refine ⟨fun q => summable_of_ne_finset_zero (s:=range q)
    (fun _ hn => ite_eq_right hn),?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mod_nn _)
    (fun q => ?_) (fade_sum (a:=3/2) (by norm_num))
  simp only [modPrice]
  rw [tsum_eq_sum (s:=range q) (fun _ hn => ite_eq_right hn)]
  simp only [sum_ite_mem,inter_self,sum_const,card_range,nsmul_eq_mul]
  by_cases hq : q = 0
  · simp [hq,fade_nn]
  have hh : (q:ℝ) = Real.exp (Real.log q) := (Real.exp_log (by positivity)).symm
  rw [fade,fade]
  conv_lhs => lhs;rw [hh]
  rw [← Real.exp_add];exact le_of_eq (by ring_nf)
lemma index_sum : Summable indexPrice :=
  mod_sum.mul_of_nonneg
    ((fade_sum (a:=3) (by norm_num)).mul_of_nonneg
      (fade_sum (a:=9/8) (by norm_num)) (fade_nn _) (fade_nn _)) mod_nn factor_nn
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Major
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
lemma coeff_bound (hC : Weyl.Controlled (1/16) C) (hs : Initial σ) [NeZero q]
    (d a m : ℕ) (y : ℝ) :
    ‖coeff d q a m σ‖ * Real.exp (3/4 * parameter q m y) ≤
      C^5 * Real.exp (3/4 * Real.log y) * (fade (5/2) q * factorPrice (d,m)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC.1
  by_cases hd : d = 0
  · rw [coeff,hd,zero_mul,LSeries.term_zero,zero_mul,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (fade_nn ..) (factor_nn _))
  have hq := NeZero.ne q
  have hl : ‖LSeries.term (fun _ => 1) (2*σ) (d*q)‖ =
      Real.exp (-2*σ*(Real.log d+Real.log q)) := by
    rw [LSeries.norm_term_eq,ite_eq_right (mul_ne_zero hd hq),norm_one,one_div,
      Real.rpow_def_of_pos (by positivity),← Real.exp_neg,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    simp;ring_nf
  rw [coeff,norm_mul,hl,norm_mul,Weyl.unit_phase,mul_one]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hC.coeff_bound d m) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  simp only [factorPrice,fade,parameter]
  rw [mul_left_comm _ (C^5),mul_assoc (C^5),← Real.exp_add,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,mul_assoc (C^5),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hv := mul_nonneg (show 0 ≤ σ-2 by linarith [hs.1])
    (add_nonneg (Real.log_natCast_nonneg d) (Real.log_natCast_nonneg q))
  linarith [Real.log_natCast_nonneg d]
def physicalCost (h : ℕ) (C y : ℝ) :=
  C^5 * Real.exp (3/4 * Real.log y) * Trace.pulsePrice (h+7) * (3+2*y^2)
lemma physicalCost_nn (h : ℕ) (hc : 0 ≤ C) (y : ℝ) : 0 ≤ physicalCost h C y := by
  have := Trace.pulsePrice_pos (h+7)
  unfold physicalCost;positivity
theorem term_bound (hC : Weyl.Controlled (1/16) C) (hs : Initial σ) (hy : 0 < y)
    (h : ℕ) (p : Indices) (x : ℝ) :
    ‖term h σ y p x‖ ≤ physicalCost h C y * indexPrice p * decay x := by
  have hc := physicalCost_nn h (zero_le_one.trans hC.1) y
  rcases p with ⟨⟨q,a⟩,d,m⟩
  simp only [term]
  split
  swap
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hc (index_nn _)) (decay_pos _).le
  next hp =>
    have ha := (mem_units.mp hp.2).1
    have hq : 0 < q := (Nat.zero_le _).trans_lt ha
    have : NeZero q := ⟨hq.ne'⟩
    have hh := translate_decay hy (by positivity : 0 ≤ (a:ℝ)/q)
      (by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast ha.le) x
    rw [atom,norm_mul]
    apply (mul_le_mul_of_nonneg_left (sheet_decay h hs _ _ _) (norm_nonneg _)).trans
    have hh' := mul_le_mul_of_nonneg_left
      (mul_le_mul (coeff_bound (q:=q) hC hs d a m y) hh (decay_pos _).le
        (mul_nonneg (by have := zero_le_one.trans hC.1;positivity)
          (mul_nonneg (fade_nn ..) (factor_nn _)))) (Trace.pulsePrice_pos (h+7)).le
    simp only [physicalCost,indexPrice,modPrice,ite_eq_left (mem_range.mpr ha)]
    convert hh' using 1 <;> ring
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Aggregate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
lemma major (h : ℕ) (hs : Initial σ) (hy : 0 < y) :
    ∃ c : Indices → ℝ, Summable c ∧ ∀ p x, ‖term h σ y p x‖ ≤ decay x * c p := by
  obtain ⟨C,hC⟩ := Weyl.controlled (by norm_num : (0:ℝ)<1/16)
  exact ⟨_,index_sum.mul_left (physicalCost h C y),fun p x =>
    (term_bound hC hs hy h p x).trans_eq (mul_comm ..)⟩
lemma aggregate_cont (h : ℕ) (hs : Initial σ) (hy : 0 < y) : Continuous (aggregate h σ y) := by
  obtain ⟨c,hc,hb⟩ := major (Δ₀:=Δ₀) h hs hy
  refine continuous_tsum (f:=term h σ y) (term_horizontal h σ y) hc (fun p x => ?_)
  have hn := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hb p x)) (decay_pos x)
  exact (hb p x).trans (mul_le_of_le_one_left hn (decay_le _))
lemma aggregate_decay (h : ℕ) (hs : Initial σ) (hy : 0 < y) :
    Asymptotics.IsBigO (cocompact ℝ) (aggregate h σ y) (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  obtain ⟨c,hc,hb⟩ := major (Δ₀:=Δ₀) h hs hy
  have hn : 0 ≤ ∑' p, c p := tsum_nonneg (fun p =>
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hb p 0)) (decay_pos 0))
  refine Asymptotics.IsBigO.of_bound (∑' p, c p) ?_
  filter_upwards [(eventually_cofinite_ne (0:ℝ)).filter_mono cocompact_le_cofinite] with x hx
  apply (tsum_of_norm_bounded (hc.hasSum.mul_left (decay x)) (fun p => hb p x)).trans
  rw [mul_comm,Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one)) hn
lemma aggregate_fourier (h : ℕ) (hs : Initial σ) (hy : 0 < y) (T : ℝ) :
    HasSum (fun p => 𝓕 (term h σ y p) T) (𝓕 (aggregate h σ y) T) := by
  obtain ⟨c,hc,hb⟩ := major (Δ₀:=Δ₀) h hs hy
  let F := fun p x => term h σ y p x * character T x
  have hv : Spectral.Bound F decay c := by
    refine ⟨decay_int,hc,fun p => ((term_horizontal h σ y p).mul
      (Trace.character_cont T)).measurable,fun p x => ?_⟩
    unfold F
    rw [norm_mul,Trace.character_norm,mul_one]
    exact hb p x
  have hm : Summable (fun p => 𝓕 (term h σ y p) T) := by
    refine Summable.of_norm_bounded (hc.mul_left (∫ x, decay x)) fun p => ?_
    rw [Trace.fourier_value,← integral_mul_const]
    exact norm_integral_le_of_norm_le (decay_int.mul_const _) (.of_forall (hv.le p))
  simp_rw [Trace.fourier_value]
  simp only [aggregate,← tsum_mul_right]
  change HasSum (fun p => ∫ x, F p x) (∫ x, ∑' p, F p x)
  rw [← hv.swap]
  simp_rw [Trace.fourier_value] at hm
  exact hm.hasSum
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Affine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
open Spectrum (orient)
lemma affine_integral (hy : 0 < y) (v : ℝ) (f : ℝ → ℂ) :
    (∫ x, f x) = y * ∫ t : ℝ, f (y*t-v) := by
  have hv := Measure.integral_comp_mul_left (fun x => f (x-v)) y
  rw [abs_of_pos (inv_pos.mpr hy),real_smul,ofReal_inv,integral_sub_right_eq_self] at hv
  rw [hv,mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hy.ne')]
lemma natural_wave (L : ℕ) (v : ℝ) :
    Sieve.phase (L*v) = Arch.wave L v := by
  rw [Sieve.phase,Arch.wave]
  push_cast;ring_nf
lemma physical_wave (hy : 0 < y) (ℓ : ℤ) (q a : ℕ) :
    Arch.wave ℓ ((a:ℝ)/q) = orient (ℓ*y) (phase q ℓ.natAbs a) := by
  unfold orient
  rw [phase,natural_wave,Int.natCast_natAbs]
  by_cases hp : 0 < ℓ
  · rw [abs_of_pos hp,ite_eq_left (mul_pos (by exact_mod_cast hp) hy)]
  have hn : (ℓ:ℝ)*y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hp) hy.le
  rw [ite_eq_right (not_lt.mpr hn),abs_of_nonpos (le_of_not_gt hp),
    Arch.wave,Arch.wave,← exp_conj]
  simp;ring_nf
  rw [show conj (2:ℂ) = 2 by rw [← ofReal_ofNat,conj_ofReal]]
lemma char_split (ℓ : ℤ) (y t v : ℝ) :
    character ℓ (y*t-v) = Arch.wave ℓ v * character (ℓ*y) t := by
  rw [character,character,Trace.ee,Trace.ee,Arch.wave,← exp_add]
  push_cast;ring_nf
lemma sample_shift (hy : 0 < y) (h q a : ℕ) (ℓ : ℤ) (t X σ : ℝ) :
    sheet (2*h+6) 6 0 (h+6-σ) ((y*t-(a:ℝ)/q+(a:ℝ)/q)/y) X *
      character ℓ (y*t-(a:ℝ)/q) =
    orient (ℓ*y) (phase q ℓ.natAbs a) * sheet (2*h+6) 6 (ℓ*y) (h+6-σ) t X := by
  rw [sub_add_cancel,mul_div_cancel_left₀ _ hy.ne',char_split,physical_wave hy,
    sheet,sheet,stem,stem,show character 0 t = 1 by simp [character,Trace.ee]]
  ring
lemma atom_fourier (hy : 0 < y) (h q a d m : ℕ) (ℓ : ℤ) (σ : ℝ) :
    𝓕 (atom h σ y q a d m) ℓ =
      (y:ℂ) * (coeff d q a m σ * (orient (ℓ*y) (phase q ℓ.natAbs a) *
        Trace.weight h (ℓ*y) σ (parameter q m y))) := by
  rw [Trace.fourier_value,affine_integral hy ((a:ℝ)/q)]
  unfold Trace.weight Trace.window atom
  simp_rw [mul_assoc (coeff _ _ _ _ _),sample_shift hy,integral_const_mul]
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
open Spectrum (orient)
def reorder : Indices ≃ Indices where
  toFun p := ((p.1.2,p.2.1),(p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
def chunk (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (d q a : ℕ) :=
  (y:ℂ) * (LSeries.term (fun _ => 1) (2*σ) (d*q) *
    (orient (ℓ*y) (phase q ℓ.natAbs a) *
     Trace.block d (fun m => phase q m (rep q a)) (Trace.weight h (ℓ*y) σ)
      (2*Real.log q+Real.log y)))
def collected (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (p : ℕ × ℕ) :=
  if base^2 ∣ p.2 then ∑ a ∈ units p.2, chunk h σ y ℓ p.1 p.2 a else 0
def transformed (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (p : Indices) :=
  𝓕 (term h σ y (reorder p)) ℓ
lemma one_chunk (hy : 0 < y) (h : ℕ) (σ : ℝ) (ℓ : ℤ)
    (d q a : ℕ) :
    (∑' m : ℕ, transformed h σ y ℓ ((d,q),(a,m))) =
      if allowed q a then chunk h σ y ℓ d q a else 0 := by
  by_cases hz : allowed q a
  · have he (m : ℕ) : term h σ y ((q,a),(d,m)) = atom h σ y q a d m :=
      funext fun _ => ite_eq_left hz
    simp only [transformed,reorder,Equiv.coe_fn_mk,he,ite_eq_left hz,atom_fourier hy,
      chunk,Trace.block,← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [coeff,parameter]
    ring
  simp [transformed,reorder,Trace.fourier_value,term,hz]
lemma collect_one (hy : 0 < y) (h : ℕ) (σ : ℝ) (ℓ : ℤ) (d q : ℕ)
    (hf : Summable (fun p => transformed h σ y ℓ ((d,q),p))) :
    HasSum (fun p => transformed h σ y ℓ ((d,q),p)) (collected h σ y ℓ (d,q)) := by
  rw [hf.hasSum_iff]
  rw [hf.tsum_prod]
  simp_rw [one_chunk hy,allowed]
  simp only [collected]
  by_cases hb : base^2 ∣ q
  · simp only [hb,true_and,ite_true]
    rw [tsum_eq_sum (s:=units q) (fun a ha => ite_eq_right ha)]
    exact sum_congr rfl fun a ha => ite_eq_left ha
  simp [hb]
theorem collected_sum (hs : Initial σ) (hy : 0 < y) (h : ℕ) (ℓ : ℤ) :
    HasSum (collected h σ y ℓ) (𝓕 (aggregate h σ y) ℓ) := by
  have ht : HasSum (transformed h σ y ℓ) (𝓕 (aggregate h σ y) ℓ) :=
    reorder.hasSum_iff.mpr (aggregate_fourier h hs hy ℓ)
  exact ht.prod_fiberwise (fun ⟨d,q⟩ => collect_one hy _ _ _ _ _ (ht.summable.prod_factor _))
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Modulus
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
open Trace (stem sheet drop rate ray ray_norm rate_re character)
open Weyl (fade fade_nn fade_sum)
variable {x t v : ℝ} {a : ℕ}
open Spectrum (orient point)
def residue (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (K r : ℕ) :=
  if base^2 ∣ K then
    (y:ℂ) * (LSeries.term (fun _ => 1) (2*σ) K *
      (orient (ℓ*y) (phase K ℓ.natAbs r) *
       Trace.entry K (Trace.weight h (ℓ*y) σ) (point K y) r))
  else 0
lemma log_shift (hd : 0 < d) (hq : 0 < q) (y : ℝ) :
    point (d*q) y - Real.log (d^2:ℕ) = 2*Real.log q + Real.log y := by
  rw [point,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
  push_cast;ring
lemma residue_eq (hd : 0 < d) (ha : a ∈ units q) (h : ℕ) (σ y : ℝ) (ℓ : ℤ) :
    residue h σ y ℓ (d*q) (d*a) = if base^2 ∣ q then chunk h σ y ℓ d q a else 0 := by
  have hq := lt_of_le_of_lt (Nat.zero_le _) (mem_units.mp ha).1
  unfold residue chunk
  rw [Trace.entry_eq hd rfl (mem_units.mp ha).2,log_shift hd hq,
    phase_scale_right hd.ne' (rfl : d*q=d*q)]
  by_cases hc : d.Coprime base
  · have he : base^2 ∣ d*q ↔ base^2 ∣ q :=
      ⟨(hc.symm.pow_left 2).dvd_of_dvd_mul_left,fun hz => hz.trans (dvd_mul_left ..)⟩
    simp only [he]
  simp only [Spectrum.block_zero hc,mul_zero,ite_self]
lemma collected_zero (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (hz : d*q=0) :
    collected h σ y ℓ (d,q) = 0 := by
  simp [collected,chunk,hz]
lemma collected_eq (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (hd : d ∈ K.divisors) :
    collected h σ y ℓ (d,K/d) = ∑ a ∈ units (K/d), residue h σ y ℓ K (d*a) := by
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hp (a : ℕ) (ha : a ∈ units (K/d)) :=
    residue_eq (Nat.pos_of_mem_divisors hd) ha h σ y ℓ
  simp only [he] at hp
  rw [sum_congr rfl hp]
  by_cases hb : base^2 ∣ K/d <;> simp [collected,hb]
lemma all_residues (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (K : ℕ) :
    ∑ r ∈ range K, residue h σ y ℓ K r =
      (y:ℂ) * full h ℓ.natAbs y (ℓ*y) σ K := by
  by_cases hb : base^2 ∣ K <;> simp [residue,full,Spectrum.mode,hb,mul_sum]
theorem aggregate_fiber (h : ℕ) (σ y : ℝ) (ℓ : ℤ) (K : ℕ) :
    (∑' p : (fun v : ℕ × ℕ => v.1*v.2) ⁻¹' {K}, collected h σ y ℓ p.val) =
      (y:ℂ) * full h ℓ.natAbs y (ℓ*y) σ K := by
  by_cases hz : K = 0
  · subst K
    rw [show full h ℓ.natAbs y (ℓ*y) σ 0 = 0 by simp [full],mul_zero]
    refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
    rintro ⟨⟨a,b⟩,ha⟩
    exact collected_zero _ _ _ _ ha
  rw [show (fun v : ℕ × ℕ => v.1*v.2) ⁻¹' {K} = ↑K.divisorsAntidiagonal by
      ext;simp [hz],Finset.tsum_subtype' K.divisorsAntidiagonal (collected h σ y ℓ),
    ← all_residues,all_orbits hz]
  refine (Nat.sum_divisorsAntidiagonal (fun d q => collected h σ y ℓ (d,q))).trans ?_
  exact sum_congr rfl (fun _ hd => collected_eq h σ y ℓ hd)
theorem aggregate_mode (hs : Initial σ) (hy : 0 < y) (h : ℕ) (ℓ : ℤ) :
    HasSum (fun K => (y:ℂ) * full h ℓ.natAbs y (ℓ*y) σ K) (𝓕 (aggregate h σ y) ℓ) := by
  have he := (collected_sum hs hy h ℓ).tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)
  exact he.congr_fun (fun K => (aggregate_fiber h σ y ℓ K).symm)
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
theorem aggregate_fourier_eq (hf : Coefficients h j B F) (hs : Initial σ) (hy : 0 < y)
    (ℓ : ℤ) : 𝓕 (aggregate h σ y) ℓ = (y:ℂ) * F y ℓ σ :=
  (aggregate_mode hs hy h ℓ).unique (((hf.value hy ℓ).agree hs).mul_left _)
theorem poisson (hf : Coefficients h j B F) (hs : Initial σ) (hy : 0 < y) (X : ℝ) :
    (∑' n : ℤ, aggregate h σ y (X+n)) = (y:ℂ)*series F σ y X := by
  have he : Summable (fun ℓ : ℤ => 𝓕 (aggregate h σ y) ℓ) := by
    simp_rw [aggregate_fourier_eq hf hs hy]
    exact (hf.summable (Barnes.of_initial hs) hy).mul_left _
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (aggregate_cont h hs hy)
    (by norm_num : (1:ℝ)<2) (aggregate_decay h hs hy) he,series,← tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  rw [aggregate_fourier_eq hf hs hy,fourier_coe_apply,ofReal_one,div_one,mul_assoc]
  rfl
lemma aggregate_meas_aux (h : ℕ) (σ : ℝ) :
    Measurable (fun z : ℝ × ℝ => aggregate h σ z.1 z.2) := by
  unfold aggregate
  exact Measurable.tsum (term_meas h σ)
lemma upper_meas {g : ℝ → ℝ → ℂ} (hg : Measurable (fun z : ℝ × ℝ => g z.1 z.2))
    (n : ℤ) : Measurable (fun z : ℍ => g z.im (z.re+n)) := by
  have hc : Measurable (fun z : ℍ => (z.im,z.re + n)) :=
    UpperHalfPlane.continuous_im.measurable.prodMk
      (UpperHalfPlane.continuous_re.measurable.add_const (n:ℝ))
  exact hg.comp hc
lemma aggregate_meas (h : ℕ) (σ : ℝ) (n : ℤ) :
    Measurable (fun z : ℍ => aggregate h σ z.im (z.re + n)) :=
  upper_meas (g:=aggregate h σ) (aggregate_meas_aux h σ) n
lemma series_meas_initial (hf : Coefficients h j B F) (hs : Initial σ) :
    Measurable (fun z : ℍ => series F σ z.im z.re) := by
  have he (z : ℍ) : series F σ z.im z.re =
      (∑' n : ℤ, aggregate h σ z.im (z.re+n)) / z.im := by
    rw [poisson hf hs z.im_pos,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr z.im_pos.ne')]
  simp_rw [he]
  exact (Measurable.tsum fun n => aggregate_meas h σ n).div (by fun_prop)
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Parameter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory Metric
section Parameter
variable {α : Type*} [MeasurableSpace α] {G : ℂ → α → ℂ} {D : Set ℂ} {R : ℝ}
def Visible (G : ℂ → α → ℂ) (z : ℂ) :=
  ∀ᶠ t : ℝ in 𝓝 0, Measurable (G (z+t))
lemma Visible.meas (h : Visible G z) : Measurable (G z) := by
  simpa using (show ∀ᶠ t : ℝ in 𝓝 0, Measurable (G (z+t)) from h).self_of_nhds
lemma Visible.around (h : Visible G z) :
    ∀ᶠ t : ℝ in 𝓝 0, Visible G (z+t) := by
  unfold Visible at *
  filter_upwards [h.eventually_nhds] with t ht
  have hv : Tendsto (fun u : ℝ => t+u) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t) (f:=𝓝 (0:ℝ))).add tendsto_id
  simpa only [Function.comp_def,ofReal_add,add_assoc] using hv.eventually ht
lemma meas_limit {f : ℝ → α → ℂ} {g : α → ℂ}
    (hm : ∀ᶠ t in 𝓝 0, Measurable (f t))
    (hl : ∀ a, Tendsto (fun t => f t a) (𝓝[≠] (0:ℝ)) (𝓝 (g a))) :
    Measurable g := by
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ))
    (f:= fun t => if Measurable (f t) then f t else fun _ => 0) ?_ ?_
  · intro t
    split
    · assumption
    · exact measurable_const
  apply tendsto_pi_nhds.mpr
  intro a
  apply (hl a).congr'
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [ite_eq_left ht]
lemma Visible.deriv_meas (h : Visible G z)
    (hd : ∀ a, DifferentiableAt ℂ (fun w => G w a) z) :
    Measurable (fun a => deriv (fun w => G w a) z) := by
  refine meas_limit (f:=fun t a => (t:ℂ)⁻¹ • (G (z+t) a - G z a)) ?_ ?_
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝 0, Measurable (G (z+t)) from h] with t ht
    exact (ht.sub h.meas).const_smul (t:ℂ)⁻¹
  intro a
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ofReal_ne_zero.mpr hu
  exact (hd a).hasDerivAt.tendsto_slope_zero.comp ht
lemma Visible.higher (h : Visible G z)
    (ho : IsOpen D) (hz : z ∈ D)
    (ha : ∀ a, AnalyticOnNhd ℂ (fun w => G w a) D) (n : ℕ) :
    Visible (fun w a => iteratedDeriv n (fun u => G u a) w) z := by
  induction n generalizing G with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    apply ih (G:=fun w a => deriv (fun u => G u a) w) _ (fun a w hw => (ha a w hw).deriv)
    unfold Visible
    have ht : Tendsto (fun t : ℝ => z+t) (𝓝 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x:=z)).add (continuous_ofReal.tendsto (0:ℝ))
    filter_upwards [h.around,ht.eventually (ho.mem_nhds hz)] with t ht hz'
    apply ht.deriv_meas
    intro a
    exact (ha a _ hz').differentiableAt
lemma Visible.ball_meas (h : Visible G z)
    (ho : IsOpen D) (hz : z ∈ D)
    (hd : ∀ a, DifferentiableOn ℂ (fun u => G u a) D)
    (hr : ball z R ⊆ D) (hw : w ∈ ball z R) : Measurable (G w) := by
  have he (a : α) := Complex.taylorSeries_eq_on_ball' hw ((hd a).mono hr)
  change Measurable (fun a => G w a)
  simp_rw [← he]
  refine Measurable.tsum fun n => ?_
  exact (((h.higher ho hz (fun a => (hd a).analyticOnNhd ho) n).meas.const_mul _).mul_const _)
lemma of_near_meas (h : ∀ᶠ x in 𝓝 z, Measurable (G x)) : Visible G z := by
  have ht : Tendsto (fun t : ℝ => z+t) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x:=z)).add (continuous_ofReal.tendsto (0:ℝ))
  exact ht.eventually h
theorem Visible.extend (h : Visible G z)
    (ho : IsOpen D) (hc : IsPreconnected D) (hz : z ∈ D)
    (hd : ∀ a, DifferentiableOn ℂ (fun u => G u a) D) (hw : w ∈ D) : Measurable (G w) := by
  let V := {x | ∀ᶠ u in 𝓝 x, Measurable (G u)}
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hZ : z ∈ V := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    exact (eventually_mem_set.mpr (ball_mem_nhds z hr)).mono fun _ ht =>
      h.ball_meas ho hz hd hr' ht
  suffices hs : D ⊆ V from (show ∀ᶠ u in 𝓝 w, Measurable (G u) from hs hw).self_of_nhds
  apply hc.subset_of_closure_inter_subset hV ⟨z,hz,hZ⟩
  rintro u ⟨hu,hD⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hD)
  obtain ⟨v,hv,hdv⟩ := Metric.mem_closure_iff.mp hu (r/2) (half_pos hr)
  have hsv : ball v (r/2) ⊆ D := by
    refine Set.Subset.trans ?_ hr'
    intro x hx
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x v u,dist_comm u v]
  have hvd := hsv (mem_ball_self (half_pos hr))
  have hnv : ball v (r/2) ∈ 𝓝 u := isOpen_ball.mem_nhds (mem_ball.mpr hdv)
  exact (eventually_mem_set.mpr hnv).mono fun _ ht =>
    (of_near_meas hv).ball_meas ho hvd hd hsv ht
end Parameter
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Continued
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
lemma region_open : IsOpen {s | Region s} :=
  (isOpen_lt (continuous_const (y:=(3/8:ℝ))) continuous_re).inter
  (isOpen_lt continuous_re (continuous_const (y:=(17/8:ℝ))))
lemma region_pre : IsPreconnected {s | Region s} :=
  ((convex_halfSpace_re_gt (3/8:ℝ)).inter (convex_halfSpace_re_lt (17/8))).isPreconnected
lemma initially (G : ℂ → ℍ → ℂ) (hm : ∀ {σ}, Initial σ → Measurable (G σ)) :
    Visible G (33/16) := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Set.Ioo (-(1/16)) (1/16) :=
    eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [ht] with t ht
  rw [show (33/16 : ℂ) + t = ((33/16+t:ℝ):ℂ) by push_cast;rfl]
  exact hm ⟨by linarith [ht.1],by linarith [ht.2]⟩
theorem meas_continuation {G : ℂ → ℍ → ℂ}
    (hm : ∀ {σ}, Initial σ → Measurable (G σ))
    (hd : ∀ (z : ℍ) {s}, Region s → DifferentiableAt ℂ (fun w => G w z) s)
    (hs : Region s) : Measurable (G s) :=
  (initially G hm).extend region_open region_pre
    (by norm_num [Region]) (fun z _ hz => (hd z hz).differentiableWithinAt) hs
theorem series_meas (hf : Coefficients h j B F) (hs : Region s) :
    Measurable (fun z : ℍ => series F s z.im z.re) :=
  meas_continuation (G:=fun w z => series F w z.im z.re)
    (fun {_} => series_meas_initial hf) (fun z _ hw => hf.series_diff hw z.im_pos z.re) hs
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Arrange
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
lemma decay_sum (X : ℝ) : Summable (fun n : ℤ => decay (X+n)) := by
  refine Summable.of_norm_bounded_eventually (waveMass_sum.mul_left (2+2*X^2)) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have he : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (decay_pos _).le,decay,waveMass,← one_div,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2*X+n),sq_nonneg (X*(X+n))]
lemma rearrange {a : Indices → ℤ → ℂ} (ha : Summable (Function.uncurry a)) :
    (∑' n : ℤ, ∑' i : Indices, a i n) =
      ∑' q : ℕ, ∑' r : ℕ, ∑' n : ℤ, ∑' v : ℕ × ℕ, a ((q,r),v) n := by
  rw [ha.tsum_comm]
  refine ha.prod.tsum_prod.trans (ha.prod.prod.tsum_prod.trans ?_)
  refine tsum_congr fun q => tsum_congr fun r => ?_
  have hi : Function.Injective (fun p : (ℕ × ℕ) × ℤ => (((q,r),p.1),p.2)) := by
    rintro ⟨_,_⟩ ⟨_,_⟩ e
    simpa using e
  have hs : Summable (Function.uncurry (fun v n => a ((q,r),v) n)) := ha.comp_injective hi
  exact hs.tsum_comm.symm
def packet (h : ℕ) (σ : ℝ) (τ : ℍ) (q a : ℕ) (n : ℤ) :=
  ∑' v : ℕ × ℕ, term h σ τ.im ((q,a),v) (τ.re+n)
lemma packet_zero (h : ℕ) (σ : ℝ) (τ : ℍ) {a : ℕ} (ha : ¬allowed q a) (n : ℤ) :
    packet h σ τ q a n = 0 := by simp [packet,term,ha]
lemma packet_tsum (h : ℕ) (hs : Initial σ) (τ : ℍ) :
    (∑' n : ℤ, aggregate h σ τ.im (τ.re+n)) =
      ∑' q : ℕ, ∑' a : ℕ, ∑' n : ℤ, packet h σ τ q a n := by
  apply rearrange (a:=fun i n => term h σ τ.im i (τ.re+n))
  obtain ⟨c,hc,hb⟩ := major (Δ₀:=Δ₀) h hs τ.im_pos
  have hn : 0 ≤ c := fun p => nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hb p 0)) (decay_pos 0)
  exact Summable.of_norm_bounded
    (hc.mul_of_nonneg (decay_sum τ.re) hn (fun n => (decay_pos _).le))
    (fun ⟨i,n⟩ => (hb i _).trans_eq (mul_comm ..))
lemma packet_mod [NeZero q] (h : ℕ) (σ : ℝ) (τ : ℍ) :
    (∑' a : ℕ, ∑' n : ℤ, packet h σ τ q a n) =
      ∑ a : ZMod q, ∑' n : ℤ, packet h σ τ q a.val n := by
  symm
  refine Eq.trans (b:=(∑' a : ZMod q, ∑' n : ℤ, packet h σ τ q a.val n))
    (by rw [tsum_fintype]) ?_
  apply (ZMod.val_injective q).tsum_eq (f:=fun a => ∑' n : ℤ, packet h σ τ q a n)
  intro a ha
  by_contra h₁
  have ht : ¬allowed q a := fun h' =>
    h₁ ⟨(a:ZMod q),ZMod.val_natCast_of_lt (mem_units.mp h'.2).1⟩
  exact ha (by simp [packet_zero h σ τ ht])
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Cell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure DeltaRankin
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
def Fits (W : ℍ → ℂ) (h : ℕ) (σ : ℝ) (τ : ℍ) (Z : ℂ) :=
  ∀ {q : ℕ} [NeZero q] {G : SL}, G 1 0 = q → base^2 ∣ q →
    ∀ (a : ZMod q) (n : ℤ), G 1 1 = splitInt q (a,n) →
      W (G • τ) = Z * packet h σ τ q a.val n
def cell (W : ℍ → ℂ) (h : ℕ) (σ : ℝ) (τ : ℍ) (Z : ℂ) (x : ℕ × ℤ) :=
  if hn : x.1 = 0 then if x.2 = 1 then W τ else 0
  else
    haveI : NeZero x.1 := ⟨hn⟩
    let v := (splitInt x.1).symm x.2
    Z * packet h σ τ x.1 v.1.val v.2
lemma cell_at [NeZero q] (W : ℍ → ℂ) (h : ℕ) (σ : ℝ) (τ : ℍ) (Z : ℂ)
    (a : ZMod q) (n : ℤ) :
    cell W h σ τ Z (q,splitInt q (a,n)) = Z * packet h σ τ q a.val n := by
  simp [cell,NeZero.ne q]
lemma cell_subset (W : ℍ → ℂ) (h : ℕ) (σ : ℝ) (τ : ℍ) (Z : ℂ) :
    Function.support (cell W h σ τ Z) ⊆ Set.range pos := by
  rintro ⟨q,t⟩ ht
  by_cases hq : q = 0
  · by_cases hx : t = 1
    · subst q t;exact Fold.hit_zero
    exact (ht (by simp [cell,hq,hx])).elim
  have : NeZero q := ⟨hq⟩
  obtain ⟨⟨a,n⟩,rfl⟩ := (splitInt q).surjective t
  by_cases ha : allowed q a.val
  · apply Fold.in_range (Nat.pos_of_ne_zero hq)
    rw [split_cast]
    simpa using (ZMod.isUnit_iff_coprime a.val q).mpr (mem_units.mp ha.2).2
  exact (ht (by rw [cell_at,packet_zero _ _ _ ha,mul_zero])).elim
lemma cell_eq (hp : Period W) (hw : Fits W h σ τ Z) (r : CosetIdx) :
    cell W h σ τ Z (pos r) = sieve (base^2) W τ r := by
  have he : ((base^2:ℕ):ℤ) ∣ matrix r 1 0 ↔ base^2 ∣ (pos r).1 := by
    rw [Fold.pos_first];exact_mod_cast Iff.rfl
  simp only [sieve,Fold.mask_label,he]
  by_cases hx : (pos r).1 = 0
  · obtain ⟨hv,hd⟩ := Fold.zero_values hp r hx τ
    simp [cell,hx,hd,hv]
  have : NeZero (pos r).1 := ⟨hx⟩
  obtain ⟨⟨a,n⟩,ha⟩ := (splitInt (pos r).1).surjective (pos r).2
  have hr := cell_at W h σ τ Z a n
  rw [ha] at hr
  rw [show cell W h σ τ Z (pos r) = _ from hr]
  by_cases hq : base^2 ∣ (pos r).1
  · rw [ite_eq_left hq,one_mul,values,hw (Fold.pos_first r) hq a n ((Fold.pos_second r).trans ha.symm)]
  rw [ite_eq_right hq,zero_mul,packet_zero _ _ _ (fun h' => hq h'.1),mul_zero]
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Assembly.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure DeltaRankin
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
lemma cell_summable (hp : Period W) (hw : Fits W h σ τ Z)
    (hs : Summable (values W τ)) : Summable (cell W h σ τ Z) := by
  refine (Fold.pos_inj.summable_iff ?_).mp ?_
  · exact fun x hx => Classical.byContradiction (fun h' => hx (cell_subset W h σ τ Z h'))
  exact (Fold.sieve_sum (base^2) hs).congr fun r => (cell_eq hp hw r).symm
lemma cell_tsum (hp : Period W) (hw : Fits W h σ τ Z) :
    Fold.restricted (base^2) W τ = ∑' x, cell W h σ τ Z x := by
  rw [Fold.restricted,← Fold.pos_inj.tsum_eq (cell_subset W h σ τ Z)]
  exact tsum_congr fun r => (cell_eq hp hw r).symm
lemma cell_row (hs : Summable (cell W h σ τ Z)) (q : ℕ) :
    (∑' t : ℤ, cell W h σ τ Z (q,t)) =
    (if q = 0 then W τ else 0) + Z * (∑' a : ℕ, ∑' n : ℤ, packet h σ τ q a n) := by
  by_cases hq : q = 0
  · have hn (a : ℕ) : ¬allowed 0 a := fun h' => by
      have := (mem_units.mp h'.2).1;omega
    subst q
    simp [cell,packet_zero _ _ _ (hn _)]
  have : NeZero q := ⟨hq⟩
  rw [ite_eq_right hq,zero_add,packet_mod,split_tsum (c:=q) (hs.prod_factor q),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n => cell_at _ _ _ _ _ _ _
theorem restricted_eq (hp : Period W) (hw : Fits W h σ τ Z)
    (hf : Coefficients h j B F) (hr : Initial σ) (hs : Summable (values W τ)) :
    Fold.restricted (base^2) W τ = W τ + Z * (τ.im * series F σ τ.im τ.re) := by
  have hc := cell_summable hp hw hs
  let u := fun q : ℕ => if q = 0 then W τ else 0
  let v := fun q : ℕ => Z * (∑' a : ℕ, ∑' n : ℤ, packet h σ τ q a n)
  have hu : Summable u :=
    summable_of_ne_finset_zero (s:={0}) (by
      intro i hn
      simp only [mem_singleton] at hn
      exact ite_eq_right hn)
  have hv : Summable v := (hc.prod.sub hu).congr (fun q => by
    simp only [cell_row hc,u,v,add_sub_cancel_left])
  rw [cell_tsum hp hw,hc.tsum_prod,tsum_congr (cell_row hc),hu.tsum_add hv]
  unfold u v
  rw [tsum_ite_eq,tsum_mul_left,← packet_tsum h hr τ,poisson hf hr τ.im_pos]
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Geometry
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
variable [NeZero q]
def direction (τ : ℍ) (a : ZMod q) (n : ℤ) := (τ.re+n+a.val/(q:ℝ))/τ.im
lemma point_dir (τ : ℍ) (a : ZMod q) (n : ℤ) :
    point q (splitInt q (a,n)) τ = I * τ.im * ray (direction τ a n) := by
  have hy : (τ.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr τ.im_pos.ne'
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [Fold.point_eq,split_apply,direction,ray]
  dsimp only
  push_cast
  field_simp
  linear_combination ((τ.re:ℂ)*q+n*q+a.val) * I_sq
lemma dir_unit (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n)) :
    (G 0 0:ZMod q) * a = 1 := by
  have h := Fold.act_corr hc
  rw [hd,split_cast] at h
  exact h
lemma dir_allowed (hc : G 1 0 = q) (hq : base^2 ∣ q)
    (hd : G 1 1 = splitInt q (a,n)) : allowed q a.val := by
  refine ⟨hq,mem_units.mpr ⟨a.val_lt, (ZMod.isUnit_iff_coprime _ _).mp ?_⟩⟩
  rw [ZMod.natCast_zmod_val]
  exact ⟨⟨a,(G 0 0:ZMod q),(mul_comm ..).trans (dir_unit hc hd),dir_unit hc hd⟩,rfl⟩
lemma top_ee (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n)) (m : ℕ) :
    ee (m * ((G 0 0 : ℂ) / q)) = phase q m (rep q a.val) := by
  rw [phase_std,rep_nat,ZMod.natCast_zmod_val,
    ZMod.inv_eq_of_mul_eq_one _ _ (G 0 0:ZMod q) (by rw [mul_comm];exact dir_unit hc hd)]
  rw [show (m : ZMod q)*(G 0 0:ZMod q) = (↑((m:ℤ)*G 0 0) : ZMod q) by simp,
    ZMod.stdAddChar_coe,ee]
  push_cast
  congr 1
  ring
lemma parameter_exp (hy : 0 < y) (hm : 0 < m) :
    E (-parameter q m y) = (m:ℂ) / (q^2*y) := by
  have hq := NeZero.pos q
  rw [parameter,E,neg_sub,Real.exp_sub,Real.exp_add,Real.exp_log (by positivity),
    Real.exp_log hy,two_mul,Real.exp_add,Real.exp_log (by positivity),sq]
  push_cast
  rfl
lemma dir_phase (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n)) (hm : 0 < m) (τ : ℍ) :
    ee (m * ((G • τ : ℍ):ℂ)) =
      phase q m (rep q a.val) * cexp (-(rate (direction τ a n)*E (-parameter q m τ.im))) := by
  rw [Fold.act_eq hc,hd,point_dir,mul_sub,sub_eq_add_neg,Trace.ee_add,top_ee hc hd,
    parameter_exp τ.im_pos hm,rate]
  refine congrArg (fun z => phase q m (rep q a.val) * z) ?_
  unfold ee
  apply congrArg cexp
  have ht := ray_ne (direction τ a n)
  have hy : (τ.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr τ.im_pos.ne'
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Exponent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
def power (s : ℂ) (n : ℕ) := LSeries.term (fun _ => 1) s n
def lineFactor (s : ℂ) (y : ℝ) := cexp (-s * Real.log y)
lemma power_eq {n : ℕ} (s : ℂ) (hn : n ≠ 0) : power s n = lineFactor s n := by
  rw [power,LSeries.term_of_ne_zero hn,cpow_def_of_ne_zero (by positivity),one_div,← exp_neg,
    ← ofReal_natCast,← ofReal_log (by positivity),lineFactor]
  congr 1;ring
lemma power_zero (s : ℂ) : power s 0 = 0 := rfl
lemma split_scalar (h : ℕ) (s : ℂ) (hd : d ≠ 0) (hm : m ≠ 0) (hq : q ≠ 0) (y : ℝ) :
    power s (d^2*m) * E (-parameter q m y)^(h+6) =
      lineFactor s y * power (2*s) (d*q) *
        cexp (-((h:ℂ)+6-s) * parameter q m y) := by
  rw [power_eq _ (by positivity),power_eq _ (by positivity),lineFactor,lineFactor,lineFactor,
    E,ofReal_exp,← exp_nat_mul,← exp_add,← exp_add,← exp_add,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),parameter]
  push_cast
  apply congrArg cexp
  ring
lemma ray_product (h : ℕ) (t : ℝ) :
    (ray (-t)/ray t)^h * ((ray t*ray (-t))^(h+6))⁻¹ = Trace.stem (2*h+6) 6 0 t := by
  have ht := ray_ne t
  have hn := ray_ne (-t)
  rw [Trace.stem,character,show -(0*t)=0 by ring,ofReal_zero,ee,mul_zero,exp_zero,mul_one,
    div_pow,mul_pow,pow_add,pow_add,pow_add,pow_mul',sq]
  field_simp
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
def pair (h : ℕ) (g : ℕ → ℂ) (τ : ℍ) : ℂ := τ.im^h * conj (OGP.series g τ)
variable [NeZero q]
lemma denominator (τ : ℍ) (a : ZMod q) (n : ℤ) :
    ((q:ℂ)*point q (splitInt q (a,n)) τ) = q * (I * τ.im * ray (direction τ a n)) :=
  congrArg _ (point_dir τ a n)
lemma den_sq (t : ℝ) (y : ℝ) :
    (↑(‖(q:ℂ) * (I * y * ray t)‖^2) : ℂ) =
      q^2*y^2*(ray t * ray (-t)) := by
  rw [norm_mul,norm_mul,norm_mul,norm_I,one_mul,norm_natCast,norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,ofReal_mul,ofReal_mul,ofReal_pow,ofReal_natCast,ofReal_pow,
    ray_neg,mul_conj,Complex.sq_norm,mul_assoc]
lemma dir_im (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n)) (τ : ℍ) :
    ((G • τ).im : ℂ) =
      1 / (q^2*τ.im*(ray (direction τ a n) * ray (-direction τ a n))) := by
  rw [Fold.act_im hc,hd,denominator,ofReal_div,den_sq]
  have hy : (τ.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr τ.im_pos.ne'
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h₁ := ray_ne (direction τ a n)
  have h₂ := ray_ne (-direction τ a n)
  field_simp
lemma dir_scale (hy : 0 < y) (t : ℝ) :
    1 / ((q:ℂ)^2*y*(ray t * ray (-t))) * conj ((q:ℂ) * (I*y*ray t))^2 =
      (-1:ℂ) * y * (ray (-t)/ray t) := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h₁ := ray_ne t
  have h₂ := ray_ne (-t)
  simp only [map_mul,conj_natCast,conj_I,conj_ofReal,← ray_neg,mul_pow,neg_sq,I_sq]
  field_simp
lemma pair_dir (hf : OGP.Form N (2*h) 1 g) (hc : G 1 0 = q) (hn : N ∣ q)
    (hd : G 1 1 = splitInt q (a,n)) (τ : ℍ) :
    pair h g (G • τ) =
      (-1:ℂ)^h * pair h g τ * (ray (-direction τ a n)/ray (direction τ a n))^h := by
  have hu := Rankin.char_unit_of_dvd (G:=G) (Q:=N) (by rw [hc];exact_mod_cast hn)
  rw [pair,pair,dir_im hc hd,Fold.act_form hc hn hf,MulChar.one_apply hu,one_mul,hd,
    denominator,map_mul,map_pow,pow_mul,← mul_assoc,← mul_pow,dir_scale τ.im_pos,mul_pow,mul_pow]
  ring
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
def component (h : ℕ) (s : ℂ) (τ : ℍ) (d m : ℕ) :=
  power s (d^2*m) * Weyl.coeff d m * (m*(τ.im:ℂ))^(h+6) * ee (m*(τ:ℂ))
def seed (h : ℕ) (s : ℂ) (τ : ℍ) :=
  ∑' i : ℕ × ℕ, component h s τ i.1 i.2
def weight (h : ℕ) (g : ℕ → ℂ) (s : ℂ) (τ : ℍ) :=
  pair h g τ * seed h s τ
def multiplier (h : ℕ) (g : ℕ → ℂ) (s : ℂ) (τ : ℍ) :=
  (-1:ℂ)^h * pair h g τ * lineFactor s τ.im
lemma component_left (h : ℕ) (s : ℂ) (τ : ℍ) (m : ℕ) :
    component h s τ 0 m = 0 := by simp [component,power_zero]
lemma component_right (h : ℕ) (s : ℂ) (τ : ℍ) (d : ℕ) :
    component h s τ d 0 = 0 := by simp [component,power_zero]
variable [NeZero q]
lemma power_dir (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n)) (hm : m ≠ 0) (τ : ℍ) (h : ℕ) :
    (m*((G • τ).im:ℂ))^(h+6) =
      E (-parameter q m τ.im)^(h+6) *
      ((ray (direction τ a n) * ray (-direction τ a n))^(h+6))⁻¹ := by
  rw [dir_im hc hd,parameter_exp τ.im_pos (Nat.pos_of_ne_zero hm),← inv_pow,← mul_pow]
  congr 1
  simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]
lemma component_dir (hc : G 1 0 = q) (hd : G 1 1 = splitInt q (a,n))
    (τ : ℍ) (h d m : ℕ) (σ : ℝ) :
    (ray (-direction τ a n)/ray (direction τ a n))^h * component h σ (G • τ) d m =
      lineFactor σ τ.im * atom h σ τ.im q a.val d m (τ.re+n) := by
  by_cases hd₀ : d = 0
  · subst d;simp [component_left,atom,coeff]
  by_cases hm : m = 0
  · subst m;simp [component_right,atom,coeff,Weyl.coeff,active,A_zero]
  have hv : (τ.re+n+a.val/(q:ℝ))/τ.im = direction τ a n := rfl
  rw [component,power_dir hc hd hm,dir_phase hc hd (Nat.pos_of_ne_zero hm),atom,hv,coeff,
    sheet,Trace.drop,← ray_product]
  have hm' := split_scalar h σ hd₀ hm (NeZero.ne q) τ.im
  unfold power at *
  linear_combination
    ((ray (-direction τ a n)/ray (direction τ a n))^h * Weyl.coeff d m *
      ((ray (direction τ a n)*ray (-direction τ a n))^(h+6))⁻¹ *
      phase q m (rep q a.val) * cexp (-(rate (direction τ a n)*E (-parameter q m τ.im)))) * hm'
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Fit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
lemma ee_nat (m : ℕ) : ee m = 1 := by
  have he := Unary.wave_int (c:=1) (m:ℤ)
  rw [Subsingleton.elim (((m:ℤ):ZMod 1)) 0,AddChar.map_zero_eq_one,
    Int.cast_natCast,Nat.cast_one,div_one] at he
  exact he
lemma periodic (h : ℕ) (g : ℕ → ℂ) (s : ℂ) : Period (weight h g s) := by
  intro τ
  rw [weight,pair,UpperHalfPlane.vadd_im,UpperHalfPlane.coe_vadd,ofReal_one,
    OGP.series_period,weight,pair]
  refine congrArg (_ * ·) (tsum_congr fun ⟨d,m⟩ => ?_)
  rw [component,UpperHalfPlane.vadd_im,UpperHalfPlane.coe_vadd,ofReal_one,mul_add,mul_one,
    Trace.ee_add,ee_nat,one_mul,component]
theorem fit (hf : OGP.Form N (2*h) 1 g) (hn : N ∣ base^2) (σ : ℝ) (τ : ℍ) :
    Fits (weight h g σ) h σ τ (multiplier h g σ τ) := by
  intro q _ G hc hq a n hd
  have ha := dir_allowed hc hq hd
  rw [weight,pair_dir hf hc (dvd_trans hn hq) hd,seed,packet,multiplier,
    ← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun ⟨d,m⟩ => ?_
  simp only [term,ite_eq_left ha]
  rw [mul_assoc,component_dir hc hd]
  simp only [mul_assoc]
theorem evaluate (hf : OGP.Form N (2*h) 1 g) (hn : N ∣ base^2)
    (hc : Coefficients h j B F) (hi : Initial σ)
    (hs : Summable (values (weight h g σ) τ)) :
    Fold.restricted (base^2) (weight h g σ) τ =
      pair h g τ * (seed h σ τ +
        (-1:ℂ)^h * lineFactor σ τ.im * τ.im * series F σ τ.im τ.re) := by
  rw [restricted_eq (periodic h g σ) (fit hf hn σ τ) hc hi hs,weight,multiplier]
  ring
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
def column (m d : ℕ) := Weyl.coeff d m
lemma active_symm (d m : ℕ) : active d m = active m d := by
  simp only [active,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  simp only [and_comm,Voronoi.symm d m]
lemma raw_small (m : ℕ) : ‖raw m‖ ≤ 1 := by
  rw [raw,norm_exp,Real.exp_le_one_iff,div_ofNat_re,neg_re,ofReal_re]
  linarith [Real.log_natCast_nonneg m]
lemma col_extends :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, Additive.Extend (column m) (D*(m:ℝ)^5) := by
  obtain ⟨D,l,hD,he⟩ := Additive.uniform (Δ₀:=Δ₀)
  refine ⟨D,hD,fun m => ?_⟩
  by_cases hm : 0 < m ∧ m.Coprime base
  · have h := he m hm.1 hm.2 1 one_pos (fun _ => 1) (by simp)
    simp only [Nat.cast_one,one_pow,mul_one] at h
    have h' := h.mul (raw_small m) (by positivity)
    rw [one_mul] at h'
    exact h'.congr (fun d _ => by rw [Additive.mark,mul_one,column,Weyl.coeff,active_symm,mul_comm])
  apply (Additive.Extend.zero.relax (by positivity : 0 ≤ D*(m:ℝ)^5)).congr
  intro d _
  by_cases hv : m = 0
  · simp [column,Weyl.coeff,active,hv,A_zero]
  have hc : ¬m.Coprime base := fun h => hm ⟨Nat.pos_of_ne_zero hv,h⟩
  simp [column,Weyl.coeff,active,Nat.coprime_mul_iff_left,hc]
lemma column_price (hb : Controlled (1/16) C) (hs : 3/2 ≤ s.re) (m d : ℕ) :
    ‖LSeries.term (column m) s d‖ ≤ C^5 * fade (5/4) d * fade (1/4) m := by
  have hc := zero_le_one.trans hb.1
  by_cases hd : d = 0
  · rw [hd,LSeries.term_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (fade_nn ..)) (fade_nn ..)
  rw [LSeries.norm_term_eq,ite_eq_right hd,Real.rpow_def_of_pos (by positivity),div_eq_mul_inv,
    ← Real.exp_neg,column]
  apply (mul_le_mul_of_nonneg_right (hb.coeff_bound d m) (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add,fade,fade,mul_assoc (C^5),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [Real.log_natCast_nonneg d,Real.log_natCast_nonneg m]
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Columns
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
def reserve (C : ℝ) := C^5 * ∑' d, fade (5/4) d
lemma reserve_nn (hc : 0 ≤ C) : 0 ≤ reserve C :=
  mul_nonneg (by positivity) (tsum_nonneg (fade_nn _))
lemma fade_small {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : fade a m ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Real.log_natCast_nonneg _))
lemma right_cost (hb : Controlled (1/16) C) (hs : 3/2 ≤ s.re) (m : ℕ)
    {w : ℂ} (hw : HasSum (LSeries.term (column m) s) w) :
    ‖w‖ ≤ reserve C * fade (1/4) m := by
  rw [← hw.tsum_eq]
  refine (norm_tsum_le_tsum_norm hw.summable.norm).trans ?_
  have hd := ((fade_sum (a:=5/4) (by norm_num)).mul_left (C^5)).mul_right (fade (1/4) m)
  apply (hw.summable.norm.tsum_le_tsum (column_price hb hs m) hd).trans_eq
  rw [tsum_mul_right,tsum_mul_left,reserve]
structure Columns (B : ℝ → ℝ) (A : ℕ → ℂ → ℂ) : Prop where
  nn : ∀ S, 0 ≤ B S
  diff : ∀ m, Differentiable ℂ (A m)
  right : ∀ m s, 1 < s.re → HasSum (LSeries.term (column m) s) (A m s)
  bound : ∀ {m : ℕ}, 0 < m → ∀ {s S}, Region s → ‖s‖ ≤ S →
    ‖A m (2*s)‖ ≤ B S * (m:ℝ)^5
theorem exists_columns : ∃ B A, Columns B A := by
  obtain ⟨D,hD,h⟩ := col_extends (Δ₀:=Δ₀)
  choose A hA using h
  obtain ⟨C,hb⟩ := controlled (by norm_num : (0:ℝ) < 1/16)
  have hc := reserve_nn (zero_le_one.trans hb.1)
  refine ⟨fun S => D*(2*|S|+2)^3 + reserve C,A,fun S => by positivity,
    fun m => (hA m).diff,fun m => (hA m).right,fun {m} hm {s S} hs hr => ?_⟩
  rw [add_mul]
  rcases le_total (2*s).re (3/2) with hl|hl
  · have he : ‖2*s+2‖ ≤ 2*|S| + 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_ofNat]
      gcongr;exact hr.trans (le_abs_self S)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply ((hA m).cost _ (by simp;linarith [hs.1]) hl).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 3) hD) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  apply (right_cost hb hl m ((hA m).right _ (by linarith))).trans
  exact mul_le_mul_of_nonneg_left ((fade_small (by norm_num) m).trans
    (one_le_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m))) hc
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Pulse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
def pulse (h m : ℕ) (τ : ℍ) := (m*(τ.im:ℂ))^(h+6) * ee (m*(τ:ℂ))
lemma pulse_cont (h m : ℕ) : Continuous (pulse h m) :=
  (show Continuous (fun τ : ℍ => (m*(τ.im:ℂ))^(h+6)) by fun_prop).mul
    (Trace.ee_cont.comp (by fun_prop : Continuous (fun τ : ℍ => m*(τ:ℂ))))
lemma pulse_zero (h : ℕ) (τ : ℍ) : pulse h 0 τ = 0 := by simp [pulse]
lemma pulse_norm (h m : ℕ) (τ : ℍ) :
    ‖pulse h m τ‖ = (m*τ.im)^(h+6) * Real.exp (-(2*π*(m*τ.im))) := by
  rw [pulse,norm_mul,norm_pow,norm_mul,norm_natCast,norm_real,Real.norm_of_nonneg τ.im_pos.le,
    ee,norm_exp]
  simp
lemma exp_price_nat (k : ℕ) (hx : 0 ≤ X) : X^k * Real.exp (-(2*π*X)) ≤ k.factorial := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he : X ≤ 2*π*X := le_mul_of_one_le_left hx (by linarith [Real.pi_gt_three])
  exact (pow_le_pow_left₀ hx he k).trans <| by
    rw [mul_comm (k.factorial:ℝ)]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp (2*π*X) (by positivity) _)
lemma pulse_le (h m : ℕ) (τ : ℍ) : ‖pulse h m τ‖ ≤ (h+6).factorial := by
  rw [pulse_norm]
  exact exp_price_nat _ (mul_nonneg (Nat.cast_nonneg _) τ.im_pos.le)
lemma pulse_save (h : ℕ) (hm : 0 < m) (τ : ℍ) :
    (m:ℝ)^5 * ‖pulse h m τ‖ ≤ ((h+13).factorial:ℝ) * tower τ.im^7 * (1/(m:ℝ)^2) := by
  have hy := τ.im_pos
  have h₁ := exp_price_nat (h+13) (mul_nonneg (Nat.cast_nonneg m) hy.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (tower_inv hy) 7)
      (Nat.cast_nonneg (h+13).factorial)) (by positivity))
  rw [pulse_norm,inv_pow]
  field_simp
  apply le_trans _ h₁
  exact le_of_eq (by rw [show h+13=h+6+7 by omega,pow_add _ (h+6) 7,mul_pow _ _ 7];ring)
lemma power_norm (s : ℂ) (hm : m ≠ 0) : ‖power s m‖ = fade s.re m := by
  rw [power_eq s hm,lineFactor,norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,fade]
lemma power_le (hs : 0 ≤ s.re) (m : ℕ) : ‖power s m‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm,power_zero]
  rw [power_norm _ hm]
  exact fade_small hs m
lemma power_diff (m : ℕ) : Differentiable ℂ (fun s => power s m) := by
  by_cases hm : m = 0
  · simp [hm,power_zero]
  simp_rw [power_eq _ hm,lineFactor]
  fun_prop
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
def unitTerm (A : ℕ → ℂ → ℂ) (h : ℕ) (s : ℂ) (τ : ℍ) (m : ℕ) :=
  A m (2*s) * power s m * pulse h m τ
def unitRow (A : ℕ → ℂ → ℂ) (h : ℕ) (s : ℂ) (τ : ℍ) :=
  ∑' m, unitTerm A h s τ m
def squareInv (m : ℕ) := 1 / (m:ℝ)^2
lemma squareInv_sum : Summable squareInv :=
  Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))
def cushion (B : ℝ → ℝ) (S : ℝ) (h : ℕ) := B S * (h+13).factorial
lemma unit_meas (A : ℕ → ℂ → ℂ) (h : ℕ) (s : ℂ) : Measurable (unitRow A h s) :=
  Measurable.tsum (fun m => (pulse_cont h m).measurable.const_mul _)
namespace Columns
variable (ha : Columns B A)
include ha
lemma unit_price (h : ℕ) (hs : Region s) (hr : ‖s‖ ≤ S) (τ : ℍ) (m : ℕ) :
    ‖unitTerm A h s τ m‖ ≤ (cushion B S h * tower τ.im^7) * squareInv m := by
  have hb := ha.nn S
  by_cases hm : m = 0
  · simp [hm,unitTerm,pulse_zero,squareInv]
  rw [unitTerm,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
    (power_le (s:=s) (by linarith [hs.1]) m)).trans
    (ha.bound (Nat.pos_of_ne_zero hm) hs hr)) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pulse_save h (Nat.pos_of_ne_zero hm) τ) hb).trans_eq
    (by unfold cushion squareInv;ring)
lemma unit_bound (h : ℕ) (hs : Region s) (hr : ‖s‖ ≤ S) (τ : ℍ) :
    ‖unitRow A h s τ‖ ≤ (cushion B S h * ∑' m, squareInv m) * tower τ.im^7 := by
  have hh := squareInv_sum.mul_left (cushion B S h * tower τ.im^7)
  have hn : Summable (fun m => ‖unitTerm A h s τ m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (ha.unit_price h hs hr τ) hh
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum (ha.unit_price h hs hr τ) hh).trans_eq
  rw [tsum_mul_left];ring
lemma unit_diff (h : ℕ) (hs : Region s) (τ : ℍ) :
    DifferentiableAt ℂ (fun z => unitRow A h z τ) s := by
  let S := ‖s‖ + 1
  have hd : DifferentiableOn ℂ (fun z => unitRow A h z τ) (strip S) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun m z => unitTerm A h z τ m) (squareInv_sum.mul_left (cushion B S h * tower τ.im^7))
      (fun m z hz => ?_) (strip_open S) (fun m z hz => ha.unit_price h hz.1 hz.2.le τ m)
    exact ((((ha.diff m).comp (show Differentiable ℂ (fun z : ℂ => 2*z) by fun_prop)).mul
      (power_diff m)).mul_const _).differentiableAt.differentiableWithinAt
  exact hd.differentiableAt ((strip_open S).mem_nhds ⟨hs,by unfold S;linarith⟩)
end Columns
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Scaled
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
def scaled (s : ℂ) (d m : ℕ) := power s (d^2*m) * Weyl.coeff d m
lemma scaled_eq (s : ℂ) (d m : ℕ) :
    scaled s d m = LSeries.term (column m) (2*s) d * power s m := by
  by_cases hm : m = 0
  · simp [scaled,hm,power_zero]
  by_cases hd : d = 0
  · simp [scaled,hd,power_zero]
  have he : power s (d^2*m) = power (2*s) d * power s m := by
    rw [power_eq _ (by positivity),power_eq _ hd,power_eq _ hm,lineFactor,lineFactor,lineFactor,
      Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      ← exp_add]
    push_cast
    apply congrArg cexp
    ring
  rw [scaled,he,power,LSeries.term_of_ne_zero hd,LSeries.term_of_ne_zero hd,column];ring
lemma scaled_component (h : ℕ) (s : ℂ) (τ : ℍ) (d m : ℕ) :
    component h s τ d m = scaled s d m * pulse h m τ := by
  rw [component,scaled,pulse,mul_assoc _ _ (ee _)]
lemma scaled_price (hb : Controlled (1/16) C) (hs : 2 ≤ s.re) (d m : ℕ) :
    ‖scaled s d m‖ * m ≤ C^5 * (fade (5/4) d * fade (5/4) m) := by
  have hn := zero_le_one.trans hb.1
  have hv : 0 ≤ C^5 * fade (5/4) d := mul_nonneg (by positivity) (fade_nn ..)
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,mul_zero,← mul_assoc]
    exact mul_nonneg hv (fade_nn ..)
  rw [scaled_eq,norm_mul,power_norm _ hm,← mul_assoc (C^5)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (column_price hb (s:=2*s) (by simp;linarith) m d) (fade_nn ..)) (Nat.cast_nonneg _)).trans
  rw [mul_assoc _ _ (fade s.re m),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  simp only [fade]
  conv_lhs => rhs;rw [← Real.exp_log (by positivity : 0 < (m:ℝ))]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [Real.log_natCast_nonneg m]
lemma scaled_sum_m (hs : 2 ≤ s.re) :
    Summable (fun i : ℕ × ℕ => ‖scaled s i.1 i.2‖ * (i.2:ℝ)) := by
  obtain ⟨C,hb⟩ := controlled (by norm_num : (0:ℝ)<1/16)
  have h := fade_sum (a:=5/4) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun i => scaled_price hb hs i.1 i.2)
    ((h.mul_of_nonneg h (fade_nn _) (fade_nn _)).mul_left (C^5))
lemma scaled_sum (hs : 2 ≤ s.re) :
    Summable (fun i : ℕ × ℕ => ‖scaled s i.1 i.2‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (scaled_sum_m hs)
  rintro ⟨d,m⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [scaled,power_zero]
  exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast hm : (1:ℝ) ≤ m)
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Original
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
lemma summable_component (h : ℕ) (hs : 2 ≤ s.re) (τ : ℍ) :
    Summable (fun i : ℕ × ℕ => component h s τ i.1 i.2) :=
  Summable.of_norm_bounded ((scaled_sum hs).mul_right ((h+6).factorial:ℝ))
    (fun i => by rw [scaled_component,norm_mul]
                 exact mul_le_mul_of_nonneg_left (pulse_le ..) (norm_nonneg _))
lemma Columns.unit_eq (ha : Columns B A) (h : ℕ) (hs : 2 ≤ s.re) (τ : ℍ) :
    seed h s τ = unitRow A h s τ := by
  rw [seed,← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine (summable_component h hs τ).prod_symm.tsum_prod.trans ?_
  refine tsum_congr fun m => ?_
  have hh := ha.right m (2*s) (by simp;linarith)
  refine HasSum.tsum_eq (((hh.mul_right (power s m)).mul_right (pulse h m τ)).congr_fun ?_)
  intro d
  exact (scaled_component h s τ d m).trans (by rw [scaled_eq])
lemma seed_cont (h : ℕ) (hs : 2 ≤ s.re) : Continuous (seed h s) := by
  refine continuous_tsum (f:=fun i : ℕ × ℕ => fun τ => component h s τ i.1 i.2)
    (fun i => ?_) ((scaled_sum hs).mul_right ((h+6).factorial:ℝ)) (fun i τ => ?_)
  · simp_rw [scaled_component]
    exact (pulse_cont h i.2).const_mul _
  · rw [scaled_component,norm_mul]
    exact mul_le_mul_of_nonneg_left (pulse_le ..) (norm_nonneg _)
lemma pair_cont (hf : OGP.Form N (2*h) 1 g) : Continuous (pair h g) :=
  (show Continuous (fun τ : ℍ => (τ.im:ℂ)^h) by fun_prop).mul hf.wave.cont.star
lemma pair_norm (h : ℕ) (g : ℕ → ℂ) (τ : ℍ) :
    ‖pair h g τ‖ = Fold.mag (2*h) g τ := by
  rw [pair,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg τ.im_pos.le,norm_conj,Fold.mag,
    show (((2*h:ℕ):ℝ)/2)=(h:ℝ) by push_cast;ring,Real.rpow_natCast,mul_comm]
lemma pair_bound (hf : OGP.Form N (2*h) 1 g) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, ‖pair h g τ‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  exact ⟨C,hC,fun τ => (pair_norm ..).trans_le (hc τ τ.im_pos)⟩
lemma weight_cont (hf : OGP.Form N (2*h) 1 g) (hs : 2 ≤ s.re) :
    Continuous (weight h g s) := (pair_cont hf).mul (seed_cont h hs)
end GLPrime.Eisen.Higher.Synthesis
end
end

end Ogp01AnglesTypicalProof
