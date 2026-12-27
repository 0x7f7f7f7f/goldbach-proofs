import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpApply
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.FromThree -/
section
/-! # An explicit deduction of the balanced estimate from the nonparallel sum -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {F γ ξ : ℤ → ℂ}

set_option maxRecDepth 6500 in
theorem V_bound (hf : ∀ m, ‖F m‖ ≤ 1) (hm : ‖main w F‖ ≤ w.Y^2*w.L^3*w.x^737) :
    ‖V w F‖ ≤ w.Y^2*w.L^3/w.x^125 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hu : ‖U w F‖ ≤ w.Y^2*w.L^3*w.x^738 := by
    refine (third_loss w F hf).trans ((add_le_add le_rfl hm).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_three w F hf).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  rw [div_pow,eq_div_iff (by positivity)]
  rw [Setting.L_spec]
  ring

set_option maxRecDepth 6500 in
theorem W_bound (hf : ∀ m, ‖F m‖ ≤ 1) (hg : ∀ q, ‖γ q‖ ≤ 1)
    (hv : ‖V w F‖ ≤ w.Y^2*w.L^3/w.x^125) :
    ‖W w F γ‖ ≤ w.Y^2*w.L^2/w.x^46 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := hv.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hx _)
    (w.mono (by decide : 106 ≤ 125)))
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_two w F γ hf hg).trans ?_
  have he := (add_le_add le_rfl hh : w.Y^2*w.L^3/w.x^106 + ‖V w F‖ ≤ _)
  rw [← two_mul] at he
  have ht := he.trans (mul_le_mul_of_nonneg_right w.two (by positivity))
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp)

set_option maxRecDepth 6500 in
theorem from_three (w : Setting) (F ξ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1)
    (hi : ∀ n, ‖ξ n‖ ≤ 1) (hm : ‖main w F‖ ≤ w.Y^2*w.L^3*w.x^737) :
    raw w.M w.N w.Q w.a F ξ ≤ w.Y^2/w.x^11 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  obtain ⟨γ,hg,he⟩ := square_one w F ξ hf hi
  have hw := W_bound hf hg (V_bound hf hm)
  have hh := hw.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hx _)
    (w.mono (by decide : 38 ≤ 46)))
  have ht := (add_le_add le_rfl hh : w.Y^2*w.L^2/w.x^38 + ‖W w F γ‖ ≤ _)
  rw [← two_mul] at ht
  have hb : (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ) ≤
      w.L/w.x*(w.Y^2/w.x^11) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu := ht.trans (mul_le_mul_of_nonneg_right w.two (by positivity))
    exact he.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp))
  have hc : w.L/w.x ≤ (w.pool.card:ℝ) := (div_le_iff₀ hx).mpr w.pool_enough
  exact le_of_mul_le_mul_left (hb.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    ((div_pos hl hx).trans_le hc)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.FiniteRaw -/
section
/-! # The balanced estimate at finite scales with uniform elementary losses -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

set_option maxRecDepth 6500 in
theorem finite_main (w : Setting) [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) :
    ‖main w F‖ ≤ w.Y^2 := by
  have hx := w.xp
  have hy := w.yp
  rw [packet_sum]
  have hh := sum_le_card_nsmul (packets w) (fun p => ‖mass w p F‖)
    (w.x^2*rate w.Y w.scaleU) fun _ h => mass_bound hf hs hu hc h
  rw [nsmul_eq_mul] at hh
  refine (norm_sum_le _ _).trans (hh.trans ((mul_le_mul_of_nonneg_right
    (packet_count w) (mul_nonneg (sq_nonneg _) (rate_nonneg (by rw [Setting.scaleU];positivity) _))).trans ?_))
  rw [rate,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by unfold Setting.scaleU;positivity)]
  calc
    _ = w.Y^2*w.x^22002 := by rw [Setting.K_spec];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      rw [Setting.scaleU,← pow_mul]
      exact w.mono (by decide)) (sq_nonneg _)

set_option maxRecDepth 6500 in
theorem finite_raw (w : Setting) [Fact P.Prime] {ξ : ℤ → ℂ} (hf : Model w.M F f)
    (hF : ∀ i, ‖F i‖ ≤ 1) (hi : ∀ i, ‖ξ i‖ ≤ 1)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) :
    raw w.M w.N w.Q w.a F ξ ≤ w.Y^2/w.x^11 := by
  refine from_three w F ξ hF hi ((finite_main w hf hs hu hc).trans ?_)
  exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 3)
    (w.xone.trans w.xL))).trans (le_mul_of_one_le_right
      (mul_nonneg (sq_nonneg _) (pow_nonneg w.Lpos.le _)) (one_le_pow₀ w.xone))

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PowerInput -/
section
/-! # Putting the finite estimates on a uniform power scale -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

variable {δ Y : ℝ} {a : ℤ}

theorem eventual_scale (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, FreeNumerator.Scale Y (Y^δ) := by
  have he : 0 < δ/2 := by linarith
  obtain ⟨C,_,hC⟩ := FreeNumerator.Scale.exists_mul he
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop he).eventually
    (eventually_ge_atTop C)] with Y hy hc
  have hp : 0 < Y := by linarith
  refine (hC Y hy).increase ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add hp,show δ/2+δ/2=δ by ring]

theorem eventual_columns (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ w : Setting, w.Y = Y → w.x = Y^δ → ColumnEstimate w := by
  obtain ⟨C,_,hC⟩ := finite_uniform 32 hd
  filter_upwards [(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C)]
    with Y hc w hY hx
  subst Y
  rw [← hx] at hc
  intro d P _ _ D s Q g h hj
  refine (hC h hj).trans ?_
  rw [← hx,sq]
  have hp := w.xp
  have hy := w.yp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le)
    (by unfold rate Setting.scaleU;positivity)

set_option maxRecDepth 6500 in
theorem scales_delta (w : Setting) (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16)
    (hx : w.x = w.Y^δ) : Scales w.Y w.height w.scaleU := by
  have hp := w.yp
  have he : w.height = w.Y^(492800*δ/16) := by
    rw [w.hpower,hx,← Real.rpow_mul_natCast hp.le]
    congr 1;norm_num;ring
  have hh : w.scaleU = w.Y^(492800*δ/32) := by
    rw [Setting.scaleU,hx,← Real.rpow_mul_natCast hp.le]
    congr 1;norm_num;ring
  rw [hh]
  exact scales_of_power (by positivity) hu w.yone w.htwo he.le

theorem room_delta (hy : 1 ≤ Y) (hu : 492800*δ ≤ rho 4/16) :
    (Y^δ)^1000000 ≤ Y := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
  have he : δ*((1000000:ℕ):ℝ) ≤ 1 := by
    norm_num [rho] at hu ⊢
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hy he).trans_eq (Real.rpow_one Y)

theorem field_delta (w : Setting) {P : ℕ} [Fact P.Prime] {f : ZMod P → ℂ}
    (hx : w.x = w.Y^δ) (hu : gowersNorm 3 f ≤ w.Y^(-(492800*δ))) :
    gowersNorm 3 f ≤ 1/w.scaleU^32 := by
  have hp := w.yp
  rw [Setting.scaleU,hx,← pow_mul,← Real.rpow_mul_natCast hp.le,
    show δ*((15400*32:ℕ):ℝ) = 492800*δ by norm_num;ring]
  rwa [Real.rpow_neg hp.le,← one_div] at hu

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PowerRaw -/
section
/-! # The balanced bound for growing right-hand sides and variable exponents -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

variable {ν δ Y M : ℝ} {a : ℤ}

def inRange (Y ν M : ℝ) := Y^(1-ν) ≤ M ∧ M ≤ Y^(1+ν)

theorem inRange.balanced (hy : 1 ≤ Y) (hν : ν ≤ 5*δ) (h : inRange Y ν M) :
    balanced Y (Y^δ) M := by
  have hp := zero_lt_one.trans_le hy
  rw [Amplification.balanced,← Real.rpow_mul_natCast hp.le,
    show δ*((5:ℕ):ℝ) = 5*δ by norm_num;ring]
  have hl := (Real.rpow_le_rpow_of_exponent_le hy hν)
  obtain ⟨hl',hu⟩ := h
  rw [Real.rpow_sub hp,Real.rpow_one] at hl'
  rw [Real.rpow_add hp,Real.rpow_one] at hu
  exact ⟨(div_le_div_of_nonneg_left hp.le (by positivity) hl).trans hl',
    hu.trans (mul_le_mul_of_nonneg_left hl hp.le)⟩

def cutWeight (M : ℝ) (F : ℤ → ℂ) := fun z => if z ∈ dyad M then F z else 0

theorem cut_unit {F : ℤ → ℂ} (h : ∀ i ∈ dyad M, ‖F i‖ ≤ 1) :
    ∀ z, ‖cutWeight M F z‖ ≤ 1 := by
  intro z
  rw [cutWeight]
  split
  · exact h z ‹_›
  · simp

theorem cut_raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :
    raw M N Q a (cutWeight M F) (cutWeight N ξ) = raw M N Q a F ξ := by
  refine sum_congr rfl fun q _ => congrArg norm (sum_congr rfl fun n hn =>
    sum_congr rfl fun m hm => ?_)
  simp only [cutWeight,ite_eq_left hn,ite_eq_left (mem_filter.mp hm).1]

def PowerBound (δ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    a ≠ 0 → |(a:ℝ)| ≤ Y^δ →
    inRange Y (5*δ) M → inRange Y (5*δ) N → inRange Y (5*δ) Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-(492800*δ)) → raw M N Q a F ξ ≤ Y^(2-11*δ)

theorem power_bound (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16) :
    PowerBound δ := by
  filter_upwards [eventual_scale hd,eventual_columns hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((2:ℝ)^30))]
    with Y hs hc hx a M N Q P _ F ξ f ha hb hM hN hQ hf hi hg
  have hy := hs.xone
  have hp := hs.xpos
  let w : Setting := ⟨a,Y,Y^δ,M,N,Q,ha,hb,hx,room_delta hy hu,hs,
    hM.balanced hy le_rfl,hN.balanced hy le_rfl,hQ.balanced hy le_rfl⟩
  have ht : Model w.M (cutWeight M F) f :=
    ⟨hf.lower,hf.upper,hf.unit,fun i hi => by rw [cutWeight,ite_eq_left hi];exact hf.agree i hi⟩
  have hF : ∀ i ∈ dyad M, ‖F i‖ ≤ 1 := fun i hj => by rw [← hf.agree i hj];exact hf.unit _
  have he := finite_raw w ht (cut_unit hF) (cut_unit hi) (scales_delta w hd hu rfl)
    (field_delta w (δ := δ) rfl hg) (hc w rfl rfl)
  change raw M N Q a (cutWeight M F) (cutWeight N ξ) ≤ Y^2/(Y^δ)^11 at he
  rw [cut_raw,← Real.rpow_mul_natCast hp.le,
    show δ*((11:ℕ):ℝ) = 11*δ by norm_num;ring] at he
  rwa [Real.rpow_sub hp,Real.rpow_two]

end Amplification

end
end
end Complements
end

/- KloostermanComplements.BalancedProducts -/
section
/-! # Proposition 4.1 with the published constants and an enlarged range -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

def eta : ℝ := 1/10^17
def nu := 5*eta/2
def sigma := 2*eta
def cRaw := 280000*eta

def BalancedBound (a : ℤ) (ν c σ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    inRange Y ν M → inRange Y ν N → inRange Y ν Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-c) → raw M N Q a F ξ ≤ Y^(2-σ)

variable {a : ℤ} {ν c σ ν' c' σ' δ : ℝ}

theorem inRange.widen {Y M : ℝ} (h : inRange Y ν M) (hy : 1 ≤ Y) (he : ν ≤ ν') :
    inRange Y ν' M :=
  ⟨(Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_left he 1)).trans h.1,
    h.2.trans (Real.rpow_le_rpow_of_exponent_le hy (add_le_add_right he 1))⟩

theorem BalancedBound.weaken (h : BalancedBound a ν c σ)
    (hn : ν' ≤ ν) (hc : c ≤ c') (hs : σ' ≤ σ) : BalancedBound a ν' c' σ' := by
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y hY hy M N Q P _ F ξ f hM hN hQ hf hi hg
  exact (hY (hM.widen hy hn) (hN.widen hy hn) (hQ.widen hy hn) hf hi
    (hg.trans (Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg hc)))).trans
    (Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_left hs 2))

theorem balanced_family (ha : a ≠ 0) (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16) :
    BalancedBound a (5*δ) (492800*δ) (11*δ) := by
  filter_upwards [power_bound hd hu,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop |(a:ℝ)|)] with Y hh hx
  exact hh ha hx

/- At the same uniformity threshold the range and the saving can both increase. -/
theorem proposition_4_1_stronger (ha : a ≠ 0) :
    BalancedBound a (125*eta/44) cRaw (25*eta/4) := by
  have he := balanced_family ha (δ := 25*eta/44)
    (by norm_num [eta]) (by norm_num [rho,eta])
  exact he.weaken (by norm_num [eta]) (by norm_num [eta,cRaw]) (by norm_num [eta])

/- Proposition 4.1. The implicit constant can be taken to be one for all
sufficiently large Y. The field function is allowed arbitrary 1-bounded
values away from the dyad provided the order-three norm is small. -/
theorem proposition_4_1 (ha : a ≠ 0) : BalancedBound a nu cRaw sigma :=
  (proposition_4_1_stronger ha).weaken (by norm_num [nu,eta]) le_rfl (by norm_num [sigma,eta])

end Amplification

end
end
end Complements
end
