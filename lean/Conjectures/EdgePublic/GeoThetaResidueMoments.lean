import Mathlib

namespace Theta129

noncomputable def wave (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n:ℝ)*t:ℝ):ℂ))

noncomputable def base (a y : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi*(1/2)*(n:ℝ)^2:ℝ):ℂ) -
    ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))

noncomputable def conv (k : ℕ) (c : ℤ → ℂ) (s : ℤ) : ℂ :=
  ∑' v : Fin k → ℤ, if ∑ j, v j = s then ∏ j, c (v j) else 0

noncomputable def amp (a : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ∑' v : Fin k → ℤ, if ∑ j, v j = s then
    ∏ j, (if (v j*(v j-1)/2) % 2 = 0 then (1:ℝ) else -1)*
      Real.exp (-Real.pi*a*(v j:ℝ)^2) else 0

noncomputable def mass (a : ℝ) (k : ℕ) (s : ℤ) (y : ℝ) : ℝ :=
  ‖conv k (base a y) s‖ ^ 2

end Theta129

namespace Jac129

open Theta129

noncomputable def z (a t y : ℝ) : ℂ :=
  ((t/(2*Real.pi) : ℝ) : ℂ) + ((y*Real.sqrt a : ℝ) : ℂ)*Complex.I

noncomputable def tau (a : ℝ) : ℂ := ⟨1/2,a⟩

theorem term (a : ℝ) (ha : 0 < a) (t y : ℝ) (n : ℤ) :
    base a y n * wave n t =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a t y) (tau a) := by
  rw [base, wave, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [sq (n:ℂ)]
  apply Complex.ext <;>
    simp only [z, tau, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im] <;> norm_num
  · linear_combination -Real.pi*(n:ℝ)^2 * Real.sq_sqrt ha.le
  · field_simp
    ring

theorem summ (a : ℝ) (ha : 0 < a) (y : ℝ) :
    Summable (fun n => ‖base a y n‖) := by
  have hs := (summable_jacobiTheta₂_term_iff (z a 0 y) (tau a)).mpr ha
  have he (n : ℤ) : base a y n =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a 0 y) (tau a) := by
    simpa [wave] using term a ha 0 y n
  simp only [he]
  exact (hs.mul_left _).norm

theorem cont (a : ℝ) (ha : 0 < a) :
    Continuous (fun p : ℝ × ℝ => ∑' n : ℤ, base a p.2 n * wave n p.1) := by
  have hJ : Continuous (fun w : ℂ => jacobiTheta₂ w (tau a)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (differentiableAt_jacobiTheta₂_fst w (τ := tau a) ha).continuousAt
  have hz : Continuous (fun p : ℝ × ℝ => z a p.1 p.2) := by
    unfold z
    fun_prop
  simp only [term a ha, tsum_mul_left]
  exact Continuous.mul (by fun_prop) (hJ.comp hz)

end Jac129

namespace Hor129

open Theta129 MeasureTheory AddCircle

theorem tensor (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    HasSum (fun v : Fin k → ℤ => ∏ j, c (v j)) ((∑' n, c n)^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)).hasSum_iff]
    have hp : Summable (fun a : ℤ × (Fin k → ℤ) => c a.1 * ∏ j, c (a.2 j)) :=
      summable_mul_of_summable_norm (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j))
        hc ih.summable.norm
    simp only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have h₀ := HasSum.mul (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j)) hc.of_norm.hasSum ih hp
    exact h₀

theorem grouped (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    HasSum (conv k c) ((∑' n, c n)^k) := by
  have h := (tensor k c hc).tsum_fiberwise (fun v => ∑ j, v j)
  convert h using 1
  funext s
  rw [tsum_subtype _ (fun v : Fin k → ℤ => ∏ j, c (v j))]
  unfold Theta129.conv
  apply tsum_congr
  intro v
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

theorem powerSeries (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) (t : ℝ) :
    (∑' n : ℤ, c n * wave n t)^k = ∑' s, conv k c s * wave s t := by
  have h : Summable (fun n => ‖c n * wave n t‖) := by
    simpa [norm_mul, wave, Complex.norm_exp] using hc
  rw [← (grouped k (fun n => c n * wave n t) h).tsum_eq]
  apply tsum_congr
  intro s
  unfold Theta129.conv
  rw [← tsum_mul_right]
  apply tsum_congr
  intro v
  by_cases hv : ∑ j, v j = s
  · rw [ite_eq_left hv, ite_eq_left hv, Finset.prod_mul_distrib, ← hv]
    congr 1
    simp only [wave, ← Complex.exp_sum, Int.cast_sum, Finset.sum_mul, Complex.ofReal_sum,
      Finset.mul_sum]
  · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]

theorem circle (T : ℝ) (hT : 0 < T) (d : ℤ → ℂ) (hd : Summable (fun n => ‖d n‖)) :
    let _ : Fact (0 < T) := ⟨hT⟩
    HasSum (fun n => ‖d n‖^2)
      (T⁻¹ * ∫ t in (0:ℝ)..T, ‖∑' n, fourier n (t : AddCircle T) • d n‖^2) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let g (x : AddCircle T) : ℂ := ∑' n, fourier n x • d n
  have hg : Continuous g := by
    apply continuous_tsum (f := fun n (x : AddCircle T) => fourier n x • d n)
      (fun _ => by fun_prop) hd
    intro n x
    simp
  have hl : MemLp g 2 haarAddCircle := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he : fourierCoeff g = d := fourierCoeff_tsum_fourier_smul hd
  have hp := hasSum_sq_fourierCoeff hl.toLp
  have hi : (∫ t : AddCircle T, ‖hl.toLp g t‖^2 ∂haarAddCircle) =
      (∫ t : AddCircle T, ‖g t‖^2 ∂haarAddCircle) := by
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    rw [hx]
  rw [fourierCoeff_congr_ae hl.coeFn_toLp, he, hi, integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage T 0, zero_add] at hp
  exact hp

theorem parseval (k : ℕ) (_hk : 1 ≤ k) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    (∫ t in (0:ℝ)..(2*Real.pi), ‖∑' n : ℤ, c n * wave n t‖^(2*k:ℕ)) =
      (2*Real.pi)*(∑' s : ℤ, ‖conv k c s‖^2) ∧ Summable (fun s : ℤ => ‖conv k c s‖^2) := by
  have hT : 0 < 2 * Real.pi := by positivity
  let _ : Fact (0 < 2 * Real.pi) := ⟨hT⟩
  have hp := circle _ hT (conv k c) (grouped k c hc).summable.norm
  refine ⟨?_, hp.summable⟩
  rw [hp.tsum_eq, mul_inv_cancel_left₀ hT.ne']
  apply intervalIntegral.integral_congr
  intro t _
  have hw (n : ℤ) :
      fourier n (t : AddCircle (2 * Real.pi)) = wave n t := by
    rw [fourier_coe_apply]
    unfold Theta129.wave
    congr 1
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  dsimp only
  rw [Nat.mul_comm 2 k, pow_mul, ← norm_pow, powerSeries k c hc t]
  simp_rw [hw, smul_eq_mul, mul_comm (wave _ _)]

end Hor129

namespace Phase129

open Theta129

theorem tilt (k : ℕ) (s : ℤ) (f : ℤ → ℂ) (c d : ℂ) :
    ‖Theta129.conv k (fun n => Complex.exp (c + (n:ℂ)*d) * f n) s‖^2 =
      Real.exp (2*((k:ℝ)*c.re + (s:ℝ)*d.re)) * ‖Theta129.conv k f s‖^2 := by
  have he : Theta129.conv k (fun n => Complex.exp (c + (n:ℂ)*d) * f n) s =
      Complex.exp ((k:ℂ)*c + (s:ℂ)*d) * Theta129.conv k f s := by
    unfold Theta129.conv
    rw [← tsum_mul_left]
    apply tsum_congr
    intro v
    by_cases hv : ∑ j, v j = s
    · rw [ite_eq_left hv, ite_eq_left hv, Finset.prod_mul_distrib, ← Complex.exp_sum,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Int.cast_sum, hv]
    · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]
  rw [he, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  simp [Complex.mul_re]

theorem shift (a : ℝ) (k : ℕ) (s l : ℤ) (y : ℝ) :
    mass a k (s + (k:ℤ)*l) y = mass a k s (y + (l:ℝ)*Real.sqrt a) := by
  have hs : Theta129.conv k (base a y) (s + (k:ℤ)*l) =
      Theta129.conv k (fun n => base a y (n+l)) s := by
    unfold Theta129.conv
    rw [← (Equiv.addRight (fun _ : Fin k => l)).tsum_eq]
    apply tsum_congr
    intro v
    change (if (∑ j, (v j+l)) = s + (k:ℤ)*l then ∏ j, base a y (v j+l) else 0) = _
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_left_inj]
  let c := ((Real.pi/2*(l:ℝ)^2:ℝ):ℂ)*Complex.I
  let d := ((Real.pi*(l:ℝ):ℝ):ℂ)*Complex.I
  have he : (fun n => base a y (n+l)) = fun n : ℤ =>
      Complex.exp (c + (n:ℂ)*d) * base a (y+(l:ℝ)*Real.sqrt a) n := by
    funext n
    unfold base
    rw [← Complex.exp_add]
    congr 1
    dsimp only [c, d]
    push_cast
    ring
  unfold mass
  rw [hs, he, tilt]
  have hh (x : ℝ) : ((x:ℂ) * Complex.I).re = 0 := by simp
  rw [show c.re = 0 from hh _, show d.re = 0 from hh _]
  simp

theorem phase (n : ℤ) :
    Complex.exp ((((n*(n-1)/2:ℤ):ℂ)) * ((Real.pi:ℂ) * Complex.I)) =
      Complex.ofReal (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp only [Int.even_iff]
  split <;> simp

theorem value (a : ℝ) (ha : 0 < a) (k : ℕ) (s : ℤ) (y : ℝ) :
    mass a k s y =
      Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y)) * (amp a k s)^2 := by
  let f := fun n : ℤ => (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1)*
    Real.exp (-Real.pi*a*(n:ℝ)^2)
  let c := ((-Real.pi*y^2:ℝ):ℂ)
  let d := ((-2*Real.pi*Real.sqrt a*y:ℝ):ℂ) + ((Real.pi/2:ℝ):ℂ)*Complex.I
  have hcoef : Theta129.conv k (fun n => (f n : ℂ)) s = (amp a k s : ℂ) := by
    unfold Theta129.conv amp
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro v
    split
    · rw [Complex.ofReal_prod]
    · exact Complex.ofReal_zero.symm
  have he : base a y = (fun n : ℤ => Complex.exp (c+(n:ℂ)*d) * (f n:ℂ)) := by
    funext n
    have hm : 2*(n*(n-1)/2) = n*(n-1) := by
      apply Int.mul_ediv_cancel'
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    have hmc : 2*((n*(n-1)/2:ℤ):ℂ) = (n:ℂ)*((n:ℂ)-1) := by exact_mod_cast hm
    have hs : (Real.sqrt a:ℂ)^2 = (a:ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
    dsimp only [base, f, c, d]
    rw [Complex.ofReal_mul (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1), ← phase,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination -(Real.pi:ℂ)*Complex.I/2 * hmc - (Real.pi:ℂ)*(n:ℂ)^2 * hs
  have hcr : c.re = -Real.pi*y^2 := Complex.ofReal_re _
  have hdr : d.re = -2*Real.pi*Real.sqrt a*y := by
    dsimp only [d]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  unfold mass
  rw [he, tilt, hcr, hdr, hcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show 2*((k:ℝ)*(-Real.pi*y^2)+(s:ℝ)*(-2*Real.pi*Real.sqrt a*y)) =
    -2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y) by ring]

end Phase129

namespace Tile129

theorem splitSum (k : ℕ) (hk : 1 ≤ k) (f : ℤ → ℝ) (hf : Summable f) :
    (∑' s : ℤ, f s) =
      ∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)), ∑' l : ℤ, f (s + (k:ℤ)*l) := by
  let a := -(((k+1)/2:ℕ):ℤ)
  let b := (((k/2:ℕ):ℤ))
  let S := Finset.Ico a b
  have hpos : 0 < (k:ℤ) := by omega
  have hlen : b = a + (k:ℤ) := by dsimp only [a, b]; omega
  have hr (n : ℤ) : a + (n-a) % (k:ℤ) ∈ S := by
    apply Finset.mem_Ico.mpr
    have hlo := Int.emod_nonneg (n-a) hpos.ne'
    have hhi := Int.emod_lt_of_pos (n-a) hpos
    omega
  let e : (↥S × ℤ) ≃ ℤ :=
    { toFun := fun x => x.1.val + (k:ℤ)*x.2
      invFun := fun n => (⟨a + (n-a) % (k:ℤ), hr n⟩, (n-a) / (k:ℤ))
      left_inv := by
        rintro ⟨s, l⟩
        obtain ⟨hs, hs'⟩ := Finset.mem_Ico.mp s.property
        have h0 : 0 ≤ s.val - a := by omega
        have h1 : s.val - a < (k:ℤ) := by omega
        have he : s.val + (k:ℤ)*l - a = s.val - a + (k:ℤ)*l := by omega
        refine Prod.ext (Subtype.ext ?_) ?_
        · change a + (s.val + (k:ℤ)*l - a) % (k:ℤ) = s.val
          rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
          omega
        · change (s.val + (k:ℤ)*l - a) / (k:ℤ) = l
          rw [he, Int.add_mul_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
      right_inv := by
        intro n
        change a + (n-a) % (k:ℤ) + (k:ℤ)*((n-a) / (k:ℤ)) = n
        rw [add_assoc, Int.emod_add_mul_ediv]
        omega }
  have he : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod, tsum_fintype]
  exact Finset.sum_coe_sort S (fun s => ∑' l : ℤ, f (s + (k:ℤ)*l))

end Tile129

namespace Vert129

open MeasureTheory
open scoped ENNReal

theorem period (T : ℝ) (hT : 0 < T) (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ y in (-T/2)..(T/2), ∑' l : ℤ, g (y+(l:ℝ)*T)) = ∫ y, g y := by
  have hdom := isAddFundamentalDomain_Ioc hT (-T/2)
  rw [show -T/2+T = T/2 by ring] at hdom
  let F (u : AddSubgroup.zmultiples T) (y : ℝ) := g (u +ᵥ y)
  have hsum : (fun y : ℝ => ∑' l : ℤ, g (y+(l:ℝ)*T)) =
      fun y => ∑' u : AddSubgroup.zmultiples T, F u y := by
    funext y
    rw [← Equiv.tsum_eq (AddSubgroup.zmultiplesEquivInt hT.ne').symm.toEquiv (fun u => F u y)]
    apply tsum_congr
    intro n
    change g (y+(n:ℝ)*T) = g ((AddSubgroup.zmultiplesEquivInt hT.ne').symm n +ᵥ y)
    rw [AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_zmultiplesEquivInt_symm_apply,
      zsmul_eq_mul, add_comm]
  rw [hsum, intervalIntegral.integral_of_le (by linarith)]
  refine Eq.trans ?_ (hdom.integral_eq_tsum'' g hg).symm
  apply integral_tsum (f := F)
  · intro u
    exact (hg.comp_add_left (u : ℝ)).aestronglyMeasurable.restrict
  · have he := hdom.lintegral_eq_tsum'' (fun y => ‖g y‖ₑ)
    exact he ▸ hg.hasFiniteIntegral.ne

theorem unfoldGauss (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) (s : ℤ) (m : ℝ) :
    let g := fun y : ℝ =>
      Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y)) * m^2
    IntervalIntegrable (fun y : ℝ => ∑' l : ℤ, g (y + (l:ℝ)*Real.sqrt a))
      MeasureTheory.volume (-Real.sqrt a/2) (Real.sqrt a/2) ∧
    (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∑' l : ℤ, g (y+(l:ℝ)*Real.sqrt a)) =
      Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2/Real.sqrt (2*(k:ℝ)) := by
  intro g
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let B := 2*Real.pi*(k:ℝ)
  let C := Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2
  let t := (s:ℝ)*Real.sqrt a/k
  have hB : 0 < B := by unfold B; positivity
  have hg : g = fun y => C * Real.exp (-B * (y+t)^2) := by
    funext y
    have he : -2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y) =
        2*Real.pi*a*(s:ℝ)^2/k + -B*(y+t)^2 := by
      calc
        _ = 2*Real.pi*(Real.sqrt a)^2*(s:ℝ)^2/k + -B*(y+t)^2 := by
          unfold B t
          field_simp
          ring
        _ = _ := by rw [Real.sq_sqrt ha.le]
    unfold g C
    rw [he, Real.exp_add]
    ring
  have hgi : Integrable g := by
    rw [hg]
    exact ((integrable_exp_neg_mul_sq hB).comp_add_right t).const_mul C
  have heq : (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∑' l : ℤ, g (y+(l:ℝ)*Real.sqrt a)) =
      Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2/Real.sqrt (2*(k:ℝ)) := by
    rw [period _ (Real.sqrt_pos_of_pos ha) g hgi, hg, integral_const_mul,
      integral_add_right_eq_self (fun y => Real.exp (-B*y^2)) t,
      integral_gaussian, show Real.pi/B = (2*(k:ℝ))⁻¹ by unfold B; field_simp,
      Real.sqrt_inv, div_eq_mul_inv C]
  refine ⟨?_,heq⟩
  by_cases hm : m = 0
  · simp [g, hm]
  · apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [heq]
    exact ne_of_gt (by positivity)

end Vert129

open Theta129

theorem Conjectures.EdgePublic.GeoThetaResidueMoments : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let tri := Real.sqrt 3/2
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

∀ a : ℝ, 0 < a → ∀ k : ℕ, 1 ≤ k →
let coeff := fun s : ℤ => ∑' v : Fin k → ℤ, if ∑ j, v j = s then
 ∏ j, (if (v j*(v j-1)/2) % 2 = 0 then (1:ℝ) else -1)*
  Real.exp (-Real.pi*a*(v j:ℝ)^2) else 0
I a (1/2) (2*(k:ℝ)) =
 (∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)),
   Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*(coeff s)^2)/Real.sqrt (2*(k:ℝ)*a))) := by
  classical
  intro U I G tri reduced a ha k hk coeff
  let h := Real.sqrt a
  let S := Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ))
  let g := fun (s : ℤ) (y : ℝ) =>
    Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*h*y)) * (coeff s)^2
  let q := fun (s : ℤ) (y : ℝ) => ∑' l : ℤ, g s (y + (l:ℝ)*h)
  let F := fun t y : ℝ => ‖∑' n : ℤ, base a y n * wave n t‖^(2*k:ℕ)
  have cF : Continuous (Function.uncurry F) := (Jac129.cont a ha).norm.pow _
  have eqF (t y : ℝ) : ‖U a (1/2) t y‖^(2*(k:ℝ)) = F t y := by
    have e : U a (1/2) t y = ∑' n : ℤ, base a y n * wave n t := by
      apply tsum_congr
      intro n
      unfold base wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold F
    rw [e, show (2*(k:ℝ)) = ((2*k:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hor (y : ℝ) : (∫ t in (0:ℝ)..(2*Real.pi), F t y) =
      (2*Real.pi) * ∑ s ∈ S, q s y := by
    obtain ⟨h1,h2⟩ := Hor129.parseval k hk (base a y) (Jac129.summ a ha y)
    change _ = (2*Real.pi) * ∑' s : ℤ, mass a k s y at h1
    rw [Tile129.splitSum k hk (fun s => mass a k s y) h2] at h1
    refine h1.trans (congrArg ((2*Real.pi)*·) ?_)
    apply Finset.sum_congr rfl
    intro s _
    apply tsum_congr
    intro l
    exact (Phase129.shift a k s l y).trans (Phase129.value a ha k s _)
  have vert (s : ℤ) : IntervalIntegrable (q s) MeasureTheory.volume (-h/2) (h/2) ∧
      (∫ y in (-h/2)..(h/2), q s y) =
        Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*(coeff s)^2/Real.sqrt (2*(k:ℝ)) :=
    Vert129.unfoldGauss a ha k hk s (coeff s)
  have hint : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc 0 (2*Real.pi) ×ˢ Set.uIoc (-h/2) (h/2)) := by
    apply (cF.continuousOn.integrableOn_compact
      (isCompact_uIcc (a:=0) (b:=2*Real.pi) |>.prod (isCompact_uIcc (a:=-h/2) (b:=h/2)))).mono_set
    exact Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc
  unfold I
  simp_rw [eqF]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  simp_rw [hor]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun s _ => (vert s).1)]
  simp_rw [fun s => (vert s).2]
  rw [← Finset.sum_div, Real.sqrt_mul (show 0 ≤ 2*(k:ℝ) by positivity)]
  unfold S
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  field_simp
