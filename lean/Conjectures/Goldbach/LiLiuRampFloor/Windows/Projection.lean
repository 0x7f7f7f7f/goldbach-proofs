import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Powers
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Smoothing
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Moments

section

/-! An absolute zero-sum cost paid once per odd conductor. The
normalization is by the square root of the original interval parameter.
The constant term in each conductor block occurs only once. -/

open Finset ArithmeticFunction AquilaHinge GoldbachR581
open CentralRamp.Explicit CentralRamp.Hybrid CentralRamp.Edge
open CentralRamp.ZeroBridge CentralRamp.Spectrum

namespace CentralRamp.Cascade
noncomputable section

def pole (X : ℕ) (δ : ℝ) := laplaceTransform (thirds X δ) 1

def criticals (X : ℕ) (δ : ℝ) (q : ℕ) [NeZero q] (χ : chars q) :=
  ∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (thirds X δ)) z

theorem exact_gamma {X : ℕ} (hx : 128 ≤ X) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 4/125) {q : ℕ} [NeZero q] {χ : chars q} (hp : χ.IsPrimitive) :
    Hybrid.gamma X δ q χ = (if q = 1 then pole X δ else 0) - criticals X δ q χ := by
  obtain ⟨huv,ha,_⟩ := compact_bounds (by exact_mod_cast hx : (128:ℝ) ≤ X) hd
  have hc : Continuous (thirds X δ) := tri_continuous _ _ hδ
  have hs := tri_support huv hδ
  unfold Hybrid.gamma pole criticals
  rw [mangoldtSum_eq_full_zero_sums_of_cubic hp hc hs (by linarith) (tri_decay huv hδ)
    (by linarith)]
  ring

theorem mass_le_log {m : ℕ} (he : Even m) {y : ℝ} (hy : 1 ≤ y) :
    mass m y ≤ Real.log y := by
  have h1 := (Nat.one_le_floor_iff y).mpr hy
  rw [← conductor_l1 he hy,← conductor_one m hy]
  exact (le_abs_self _).trans (single_le_sum (f := fun q => |conductorCoeff m y q|)
    (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨le_rfl,h1⟩))

theorem trace_cost {X : ℕ} {y a b c : ℝ} (he : Even X) (hy : 1 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F : ∀ q, chars q → ℂ) (M : ℂ)
    (h : ∀ (q : ℕ) [NeZero q], Odd q →
      (∑ χ ∈ prim q, ‖F q χ - (if q = 1 then M else 0)‖) ≤
        Real.sqrt X * (((prim q).card : ℝ) * (a * Real.log q + b) + c)) :
    mass X y * M.re ≤ (traces X y F).re +
      Real.sqrt X * (prices y a b + Real.log y * c) := by
  have hq : ‖traces X y F - mass X y • M‖ ≤
      prices y (Real.sqrt X*a) (Real.sqrt X*b) + Real.log y * (Real.sqrt X*c) := by
    rw [← principal_trace X hy M, traces_sub]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (add_le_add_left (projection_cost he
      (mul_nonneg (Real.sqrt_nonneg _) ha) (mul_nonneg (Real.sqrt_nonneg _) hb)) _)
    rw [← conductor_l1 he hy, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun q hm => ?_
    rw [norm_smul, Real.norm_eq_abs, ← mul_add]
    have hp := (real_column_mem hm).1
    have : NeZero q := ⟨hp.ne'⟩
    by_cases ho : Odd q
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_primitiveBlock_le _ _ _).trans ((h q ho).trans_eq ?_)
      rw [card_prim hp]
      ring
    · have hn : ¬ q.Coprime X := by
        intro hc
        have hq2 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
        have := Nat.eq_one_of_dvd_coprimes hc hq2 (even_iff_two_dvd.mp he)
        omega
      simp [conductor_factor X hm,sievedCoefficient,hn]
  rw [prices_scale, ← norm_neg, neg_sub] at hq
  have hu := (Complex.re_le_norm _).trans hq
  rw [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul] at hu
  linarith only [hu]

theorem pole_upper {X : ℕ} {δ : ℝ} (hx : 0 < X) (hδ : 0 < δ) (hd : δ ≤ 4/125) :
    (pole X δ).re ≤ (X:ℝ)/3 * (1+δ^2/8) := by
  have hu := Conjectures.Goldbach.GmUnsmoothPsiApAux.sinh_div_sq_le
    (show 0 < δ/2 by positivity) (by linarith)
  rw [show 2*(δ/2) = δ by ring] at hu
  rw [pole,thirds_at_one (by exact_mod_cast hx) hδ,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)

theorem principal_diff {X : ℕ} {y δ : ℝ} (hx : 0 < X) (he : Even X) (hy : 1 ≤ y)
    (hδ : 0 < δ) (hd : δ ≤ 2/125) :
    -((X:ℝ)/3 * (δ^2/2 * Real.log y)) ≤ mass X y * (pole X δ - pole X (2*δ)).re := by
  have hp : (X:ℝ)/3 ≤ (pole X δ).re :=
    thirds_main_le (Nat.cast_pos.mpr hx) hδ
  have hh := pole_upper hx (show 0 < 2*δ by positivity) (by linarith)
  have hl : -((X:ℝ)/3*(δ^2/2)) ≤ (pole X δ - pole X (2*δ)).re := by
    rw [Complex.sub_re]
    linarith only [hp,hh]
  exact le_trans (by
    linarith only [mul_le_mul_of_nonneg_right (mass_le_log he hy)
      (show (0:ℝ) ≤ X/3*(δ^2/2) by positivity)]) (mul_le_mul_of_nonneg_left hl
        (mass_nonneg he hy))

end
end CentralRamp.Cascade

end

section

/-! Estimates of a central window and of each difference of consecutive
windows, from bounds for sums over all primitive characters of each odd
conductor. -/

open Finset CentralRamp.Explicit CentralRamp.Hybrid CentralRamp.Edge
open CentralRamp.ZeroBridge CentralRamp.Spectrum GoldbachR581

namespace CentralRamp.Cascade
noncomputable section

def SumBound (X : ℕ) (F : ∀ (q : ℕ) [NeZero q], chars q → ℂ) (a b c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], Odd q → (∑ χ ∈ prim q, ‖F q χ‖) ≤
    Real.sqrt X * (((prim q).card : ℝ) * (a * Real.log q + b) + c)

def Difference (X : ℕ) (δ a b c : ℝ) : Prop :=
  SumBound X (fun q _ χ => criticals X δ q χ - criticals X (2*δ) q χ) a b c

structure Spectra (X : ℕ) : Prop where
  first : Difference X (1/250) 0.29925 1.27663 0.06458
  second : Difference X (1/125) 0.29925 1.07016 0.06926
  third : Difference X (2/125) 0.29925 0.86427 0.07861
  last : SumBound X (criticals X (4/125)) 1.59650 0.44257 1.95944

theorem Difference.combine {X : ℕ} {δ a b c a' b' c' : ℝ}
    (h : Difference X δ a b c) (h' : SumBound X (criticals X (2*δ)) a' b' c') :
    SumBound X (criticals X δ) (a+a') (b+b') (c+c') := by
  intro q hq ho
  refine le_trans ?_ ((add_le_add (h q ho) (h' q ho)).trans_eq (by ring))
  rw [← sum_add_distrib]
  exact sum_le_sum fun χ _ => norm_le_norm_sub_add _ _

theorem Spectra.full {X : ℕ} (s : Spectra X) :
    SumBound X (criticals X (1/250)) 2.49425 3.65363 2.17189 := by
  have a := s.last
  rw [show (4/125:ℝ) = 2*(2/125) by ring] at a
  have b := s.third.combine a
  rw [show (2/125:ℝ) = 2*(1/125) by ring] at b
  have c := s.second.combine b
  rw [show (1/125:ℝ) = 2*(1/250) by ring] at c
  convert s.first.combine c using 1 <;> norm_num

theorem full_window {X : ℕ} (hx : 625^3 ≤ X) (he : Even X) (s : Spectra X) :
    Budget.Estimate X (1/250) 2.49425 4.29463 2.17189 := by
  have hx' : 128 ≤ X := by omega
  have hx₁ : 1 ≤ X := by omega
  have hy : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast hx₁) (by norm_num)
  have hs := trace_cost he hy (a := 2.49425) (b := 4.29463) (c := 2.17189)
    (by norm_num) (by norm_num) (primeTwist X (1/250)) (pole X (1/250))
  have hS : 1000 ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1000^2 ≤ X by omega))
  have ht := hs (by
    intro q hq ho
    have h (χ : chars q) (hp : χ ∈ prim q) :
        ‖primeTwist X (1/250) q χ - (if q = 1 then pole X (1/250) else 0)‖ ≤
          ‖criticals X (1/250) q χ‖ + 0.641 * Real.sqrt X := by
      have hpow := primeTwist_error hx (δ := 1/250) (by norm_num) (by norm_num) χ
      have htr := compact_trivial hx' (δ := 1/250) (by norm_num) (by norm_num) χ
      have hg := exact_gamma hx' (δ := 1/250) (by norm_num) (by norm_num) (mem_prim.mp hp)
      have hm := dist_triangle (primeTwist X (1/250) q χ)
        (mangoldtSum χ (thirds X (1/250))) (Hybrid.gamma X (1/250) q χ)
      rw [norm_sub_rev] at htr
      have hu := dist_triangle (primeTwist X (1/250) q χ) (Hybrid.gamma X (1/250) q χ)
        (if q = 1 then pole X (1/250) else 0)
      simp only [dist_eq_norm] at hm hu
      have hk : ‖Hybrid.gamma X (1/250) q χ - (if q = 1 then pole X (1/250) else 0)‖ =
          ‖criticals X (1/250) q χ‖ := by
        rw [hg,sub_right_comm,sub_self,zero_sub,norm_neg]
      linarith only [hS,hpow,htr,hm,hu,hk]
    refine (sum_le_sum h).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith only [s.full q ho])
  rw [← smooth_projection hx',Complex.ofReal_re] at ht
  have hp : (X:ℝ)/3 ≤ (pole X (1/250)).re :=
    thirds_main_le (Nat.cast_pos.mpr (by omega : 0 < X)) (by norm_num)
  have hL := (abs_le.mp (error_abs (by omega : 300 ≤ X) he
    (δ := 1/250) (by norm_num) (by norm_num))).1
  rw [Budget.Estimate,density_mass hx₁]
  linarith only [ht,hL,mul_le_mul_of_nonneg_left hp (mass_nonneg he hy)]

end
end CentralRamp.Cascade

end

section

/-! Use a single price for each block of primitive characters. -/

open Finset CentralRamp.Hybrid CentralRamp.Explicit CentralRamp.Spectrum
open CentralRamp.ZeroBridge GoldbachR581

namespace CentralRamp.Cascade
noncomputable section

theorem of_windows {X : ℕ} (hx : 0 < X)
    (hd : ∀ d : ℝ, 0 < d → d ≤ 2/125 → ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ ≤
        Real.sqrt X * CompactMoment.diffShape d |z.im|)
    (hl : ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (thirds X (4/125)) z‖ ≤ Real.sqrt X * CompactMoment.lastShape |z.im|) :
    Spectra X := by
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hx
  constructor
  · intro q hq ho
    exact (CompactMoment.diff_price_0 ho).critical_sub hp (by norm_num)
      (hd _ (by norm_num) (by norm_num))
  · intro q hq ho
    exact (CompactMoment.diff_price_1 ho).critical_sub hp (by norm_num)
      (hd _ (by norm_num) (by norm_num))
  · intro q hq ho
    exact (CompactMoment.diff_price_2 ho).critical_sub hp (by norm_num)
      (hd _ (by norm_num) (by norm_num))
  · intro q hq ho
    exact (CompactMoment.last_price ho).critical_last hl

def expense (y a b c : ℝ) := prices y a b + Real.log y*c

theorem Difference.estimate {X : ℕ} {δ a b c y : ℝ} (h : Difference X δ a b c)
    (hx : 128 ≤ X) (he : Even X) (hy : 1 ≤ y)
    (hδ : 0 < δ) (hd : δ ≤ 2/125) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -((X:ℝ)/3 * (δ^2/2 * Real.log y)) ≤
      (traces X y (fun q χ => Hybrid.gamma X δ q χ - Hybrid.gamma X (2*δ) q χ)).re +
      Real.sqrt X * expense y a b c := by
  apply le_trans (principal_diff (by omega : 0 < X) he hy hδ hd)
  apply trace_cost he hy ha hb
  intro q hq ho
  refine le_trans (le_of_eq ?_) (h q ho)
  refine sum_congr rfl fun χ hχ => ?_
  rw [exact_gamma hx hδ (by linarith) (mem_prim.mp hχ),
    exact_gamma hx (show 0 < 2*δ by positivity) (by linarith) (mem_prim.mp hχ)]
  rw [← norm_neg (criticals X δ q χ - criticals X (2*δ) q χ)]
  congr 1
  split <;> ring

theorem Spectra.estimate_last {X : ℕ} (s : Spectra X)
    (hx : 128 ≤ X) (he : Even X) :
    (X:ℝ)/3 * density X ≤
      (traces X (root X) (Hybrid.gamma X (4/125))).re +
      Real.sqrt X * expense (root X) 1.59650 0.44257 1.95944 := by
  have hy : 1 ≤ root X :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hp : (X:ℝ)/3 ≤ (pole X (4/125)).re :=
    thirds_main_le (Nat.cast_pos.mpr (show 0 < X by omega)) (by norm_num)
  rw [density_mass (by omega),mul_comm]
  refine (mul_le_mul_of_nonneg_left hp (mass_nonneg he hy)).trans ?_
  apply trace_cost he hy (by norm_num) (by norm_num)
  intro q hq ho
  refine le_trans (le_of_eq ?_) (s.last q ho)
  refine sum_congr rfl fun χ hχ => ?_
  rw [exact_gamma hx (by norm_num) (by norm_num) (mem_prim.mp hχ),sub_right_comm,sub_self,
    zero_sub,norm_neg]

def fixedExpense :=
  expense 100 0.29925 1.27663 0.06458 +
  expense 250 0.29925 1.07016 0.06926 +
  expense 600 0.29925 0.86427 0.07861

def fixedDrift :=
  (1/250:ℝ)^2/2*Real.log 100 + (1/125:ℝ)^2/2*Real.log 250 + (2/125:ℝ)^2/2*Real.log 600

theorem Spectra.gamma_bound {X : ℕ} (s : Spectra X) (hx : 128 ≤ X) (he : Even X) :
    (X:ℝ)/3 * density X ≤ fourTrace X (Hybrid.gamma X) +
      Real.sqrt X * (fixedExpense + expense (root X) 1.59650 0.44257 1.95944) +
      (X:ℝ)/3 * fixedDrift := by
  have h1 := s.first.estimate hx he (y := 100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := s.second.estimate hx he (y := 250) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := s.third.estimate hx he (y := 600) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2*(1/250):ℝ) = 1/125 by ring] at h1
  rw [show (2*(1/125):ℝ) = 2/125 by ring] at h2
  rw [show (2*(2/125):ℝ) = 4/125 by ring] at h3
  rw [fourTrace,fixedExpense,fixedDrift]
  linarith only [h1,h2,h3,s.estimate_last hx he]

end
end CentralRamp.Cascade

end
