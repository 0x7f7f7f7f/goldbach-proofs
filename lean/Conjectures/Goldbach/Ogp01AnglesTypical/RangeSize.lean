import Conjectures.Goldbach.Ogp01AnglesTypical.RangeBump
import Conjectures.Goldbach.Ogp01AnglesTypical.RangeIsolation
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesTypicalProof

-- Swell.Gap
section
/-! A lower bound for the energy difference before transport errors. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Energy Finset Real
namespace GLPrime.Swell

variable {P : Plan} {n : ℕ} {z : ℝ}

lemma free_bound
    (pay : (P.r * P.kappa + 1/32) * P.score n ≤ ∑ i, (P.e n i:ℝ)) :
    (P.free n:ℝ) ≤ (P.N:ℝ) * P.b n - P.score n / 32 := by
  simp only [Plan.free,Plan.tail,Plan.N,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_sub (P.e_le n _),Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [pay, mul_le_mul_of_nonneg_left (P.low_bound n) (Nat.cast_nonneg (α:=ℝ) P.r)]

lemma omega_difference
    (pay : (P.r * P.kappa + 1/32) * P.score n ≤ ∑ i, (P.e n i:ℝ))
    (hb : 0 < P.b n) :
    1/(32*(P.N:ℝ)^2) ≤ Test.omega P n - 1/P.N := by
  have hf : (0:ℝ) < P.free n := Nat.cast_pos.mpr (hb.trans_le (P.b_le_free _))
  have hN : (0:ℝ) < P.N := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := P.score_pos n
  have hbound := free_bound pay
  have h₁ : (P.b n:ℝ) ≤ P.score n :=
    (P.b_bound n).trans (mul_le_of_le_one_left hs.le P.σ_lt.le)
  have h₂ : (P.free n:ℝ) ≤ (P.N:ℝ) * P.score n :=
    (hbound.trans (sub_le_self _ (by positivity))).trans
      (mul_le_mul_of_nonneg_left h₁ hN.le)
  rw [Test.omega,div_sub_div _ _ hf.ne' hN.ne',mul_one]
  have ht : P.score n/32 ≤ (P.b n:ℝ)*P.N-P.free n := by linarith
  calc
    _ = (P.score n/32)/((P.N*P.score n)*(P.N:ℝ)) := by field_simp
    _ ≤ _ := div_le_div₀ (by linarith) ht (by positivity) (mul_le_mul_of_nonneg_right h₂ hN.le)

lemma xgap (hz : 1024 ≤ z) :
    z^(-3:ℤ) < 1/(256*z^2) - 2*z^(-8:ℤ) := by
  have hz' : 1 ≤ z := by linarith
  have hp : 0 < z := by linarith
  have hl : z^(-8:ℤ) ≤ z^(-3:ℤ) := zpow_le_zpow_right₀ hz' (by decide)
  have hs : 3*z^(-3:ℤ) < 1/(256*z^2) := by
    rw [zpow_neg,zpow_ofNat]
    field_simp
    linarith
  linarith

lemma finite_gap (hz : 1024 ≤ z) (hn : (P.N : ℝ) ≤ z)
    (pay : (P.r * P.kappa + 1/32) * P.score n ≤ ∑ i, (P.e n i:ℝ))
    (hb : P.score n/8 ≤ (P.b n : ℝ))
    (hl : (P.loss:ℝ)/P.score n ≤ z^(-8:ℤ)) :
    z^(-3:ℤ) < Test.bound P n - idealBound P n := by
  have hs := P.score_pos n
  have hp : (0:ℝ) < P.b n := lt_of_lt_of_le (by positivity) hb
  have hN : (0:ℝ) < P.N := Nat.cast_pos.mpr (NeZero.pos _)
  have ho := omega_difference pay (Nat.cast_pos.mp hp)
  have hq : 1/(256*z^2) ≤ (P.b n/P.score n) * (Test.omega P n - 1/P.N) := by
    have h : 1/(32*z^2) ≤ 1/(32*(P.N:ℝ)^2) := by gcongr
    have h₁ : 1/8 ≤ (P.b n:ℝ)/P.score n := (le_div_iff₀ hs).mpr (by linarith)
    refine (le_trans ?_ (mul_le_mul h₁ (h.trans ho) (by positivity) (div_nonneg hp.le hs.le)))
    exact le_of_eq (by ring)
  have ht : (P.b n:ℝ) - P.loss ≤ P.short n :=
    sub_le_iff_le_add.mpr (by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (by unfold Plan.short; omega))
  have ht' : (P.short n:ℝ) ≤ P.b n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have err : ((P.b n:ℝ) - P.short n)/P.score n ≤ z^(-8:ℤ) :=
    (div_le_div_of_nonneg_right (by linarith : (P.b n:ℝ) - P.short n ≤ P.loss) hs.le).trans hl
  have hnn := div_nonneg (div_nonneg (sub_nonneg.mpr ht') hN.le) hs.le
  unfold Test.bound idealBound
  calc
    _ < _ := xgap hz
    _ ≤ (P.b n / P.score n) * (Test.omega P n - 1/P.N) -
      2*((P.b n:ℝ) - P.short n)/P.score n +
      ((P.b n:ℝ) - P.short n)/P.N/P.score n := by
        rw [mul_div_assoc 2]
        linarith only [hq,err,hnn]
    _ = _ := by ring

end GLPrime.Swell
end
end

-- Swell.Carry
section
/-! A uniform power bound on the logarithm of the carry list. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Arch P7.Energy Finset Real
namespace GLPrime.Swell

variable {P : Plan} {n : ℕ} {z : ℝ}

lemma cap_log_bound (P : Plan) (n : ℕ) :
    Real.log (P.cap n) ≤ ((2*P.u : ℕ):ℝ) * ((deg P.E:ℝ) *
      (Real.log (apron P.E) + ((1000*P.u:ℕ):ℝ) * Real.log (P.B n))) +
      (P.loss : ℝ) * Real.log P.q := by
  have ha : 0 < apron P.E := by linarith [apron_ge P.E]
  have hb := P.B_pos n
  have hq := zero_lt_one.trans P.one_lt_real
  rw [← Real.log_pow,← Real.log_mul ha.ne' (pow_pos hb _).ne',
    ← Real.log_pow,← Real.log_pow,← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (Nat.cast_pos.mpr (P.cap_pos n))
  rw [Plan.cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  gcongr
  exact box_card _ (P.radius_ge n)

structure Sizes (P : Plan) (n : ℕ) (z : ℝ) : Prop where
  large : 1024 ≤ z
  sides : (P.N:ℝ) ≤ z
  width : P.K ≤ z
  field : (deg P.E:ℝ) ≤ z
  base : log P.q ≤ z
  logBase : 1 ≤ log P.q
  apron : apron P.E ≤ z
  loss : (P.loss:ℝ) ≤ z^150
  score : z^380 ≤ P.score n
  lower : z^200 ≤ P.B n
  upper : log (P.B n) ≤ z^256

namespace Sizes
variable (H : Sizes P n z)
include H

lemma ge : 2 ≤ z := by linarith [H.large]
lemma one : 1 ≤ z := by linarith [H.ge]
lemma pos : 0 < z := by linarith [H.ge]

lemma u : Major z (P.u:ℝ) 1 :=
  .small (Nat.cast_nonneg _) ((Nat.cast_le.mpr (Nat.le_add_left _ _)).trans H.sides)

lemma r : Major z (P.r:ℝ) 1 :=
  .small (Nat.cast_nonneg _) ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans H.sides)

lemma two : Major z 2 1 := .small (by norm_num) H.ge

lemma base_cap : Major z (log P.q) 1 := .small P.log_pos.le H.base

lemma loss_cap : Major z (P.loss:ℝ) 150 :=
  ⟨Nat.cast_nonneg _,by simpa using H.loss⟩

lemma cap : Major z (log (P.cap n)) 270 := by
  have ha : Major z (Real.log (Arch.apron P.E)) 1 :=
    .small (Real.log_nonneg (by linarith [apron_ge P.E]))
      ((log_le_self (by linarith [apron_ge P.E])).trans H.apron)
  have hb : Major z (log (P.B n)) 256 :=
    ⟨log_nonneg (P.one_le_B n),by simpa using H.upper⟩
  have hf : Major z (deg P.E:ℝ) 1 := .small (by positivity) H.field
  have hk : Major z 1000 1 := .small (by norm_num) (by linarith [H.large])
  have x := ha.add ((hk.mul H.u H.pos).mul hb H.pos) H.ge
  have y := ((H.two.mul H.u H.pos).mul (hf.mul x H.pos) H.pos).add
    (H.loss_cap.mul H.base_cap H.pos) H.ge
  refine ⟨Real.log_nonneg (by exact_mod_cast P.cap_pos n),?_⟩
  refine (cap_log_bound P n).trans ?_
  push_cast
  exact y.le_power H.one 270

lemma fraction : Major z ((P.loss:ℝ)/P.score n) (-8) :=
  (H.loss_cap.div (b:=380) (by simpa using H.score) H.pos).weaken H.one (by decide)

lemma charge_bound : Major z (charge P.q (P.score n) (P.cap n)) (-110) :=
  ((H.cap.divconst H.logBase H.pos).div (b:=380) (by simpa using H.score) H.pos) |>
    (fun h => by rw [charge,← div_div];exact h)

lemma near : Major z (P.nearErr n) (-200) := by
  rw [Plan.nearErr,← one_div]
  exact (Major.unit z).div (b:=200) (by simpa using H.lower) H.pos

lemma pay_width (hσ : P.σ = 1/4) : P.score n/8 ≤ (P.b n:ℝ) := by
  have ht := (le_self_pow₀ H.one (by decide : 380 ≠ 0)).trans H.score
  have h₀ : P.σ * P.score n < (P.b n:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hσ] at h₀
  linarith [H.large]

end Sizes
end GLPrime.Swell
end
end

-- Swell.Energy
section
/-! An explicit joint bound for the two errors in the energy comparison. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Energy Real MeasureTheory

namespace GLPrime.Swell

def moment := ∫ x : ℝ, |x| ^ 3 ∂Gaussian.law 1

structure EnergySizes (P : Plan) (n : ℕ) (z : ℝ) : Prop extends Sizes P n z where
  gaussian : moment ≤ z
  chart : ‖(Arch.coords P.E).toContinuousLinearMap‖ ≤ z
  reverse : ‖(Arch.coords P.E).symm.toContinuousLinearMap‖ ≤ z

variable {P : Plan} {n : ℕ} {z : ℝ}

namespace Sizes
variable (H : Sizes P n z)
include H

lemma number {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1024) : Major z x 1 :=
  .small hl (hu.trans H.large)

lemma variance : Major z (scaleWidth P) 4 := by
  have hd : (P.r:ℝ)+2*P.u+1 ≤ 4*z := by
    linarith [H.r.le.trans_eq (zpow_one z),H.u.le.trans_eq (zpow_one z),H.one]
  have ht : P.σ + (deg P.E:ℝ)*P.K ≤ 2*z^2 := by
    have hk : 0 ≤ P.K := by linarith [P.K_ge]
    have hz := H.one
    have h := mul_le_mul H.field H.width hk H.pos.le
    nlinarith [P.σ_lt]
  refine ⟨scaleWidth_nonneg P,?_⟩
  unfold scaleWidth
  apply (mul_le_mul hd ht (add_nonneg P.σ_pos.le
    (mul_nonneg (by positivity) (by linarith [P.K_ge]))) (by linarith [H.pos])).trans
  rw [zpow_ofNat]
  have hh := mul_le_mul_of_nonneg_right (show 8 ≤ z by linarith [H.large])
    (pow_nonneg H.pos.le 3)
  linarith only [hh]

lemma total : Major z (Test.total P n) 2 :=
  ((Major.unit z).add H.r H.ge).sub (Test.total_pos P n).le (Test.total_le P n)

lemma listLoss : Major z (Energy.loss (scaleWidth P) (charge P.q (P.score n) (P.cap n))) (-46) := by
  have a := H.charge_bound
  have b := (H.variance.add a H.ge).sqrt H.one 3
  exact (a.add ((a.sqrt H.one (-55)).mul b H.pos) H.ge).weaken H.one (b:=-46) (by decide)

end Sizes

namespace EnergySizes
variable (H : EnergySizes P n z)
include H

lemma cubic : Major z (Gaussian.cubic (scaleWidth P)) 7 := by
  have hc : Major z moment 1 :=
    .small (integral_nonneg (fun _ => by positivity)) H.gaussian
  exact ((H.variance.sqrt H.one 2).pow 3 H.pos).mul hc H.pos

lemma tail_cost : Major z (Energy.tail (scaleWidth P) (z^20)) (-12) :=
  ((H.toSizes.number (x:=4) (by norm_num) (by norm_num)).mul H.cubic H.pos).divpow _ H.pos

lemma prefix_cost : Major z (preErr P n (scaleWidth P) (z^20)) (-11) := by
  have h₂ : Major z (10 * (z^20)^2) 41 :=
    (H.toSizes.number (by norm_num) (by norm_num)).mul ((Major.self H.pos.le 20).pow 2 H.pos) H.pos
  have h₃ : Major z (5 * P.nearErr n) (-199) :=
    (H.toSizes.number (by norm_num) (by norm_num)).mul H.near H.pos
  exact H.tail_cost.add (h₂.mul h₃ H.pos) H.ge

lemma pair_cost : Major z (agreeErr P n (scaleWidth P) (z^20)) (-8) := by
  have h₁ : Major z (25 * (z^20)^2 * P.nearErr n) (-159) :=
    ((H.toSizes.number (by norm_num) (by norm_num)).mul
      ((Major.self H.pos.le 20).pow 2 H.pos) H.pos).mul H.near H.pos
  have h₂ := H.two.mul (H.listLoss.add H.tail_cost H.ge) H.pos
  have h₃ := (H.two.mul H.near H.pos).mul H.variance H.pos
  exact (h₁.add h₂ H.ge).add h₃ H.ge

lemma initial_cost : Major z (initErr P n (scaleWidth P) (z^20)) (-4) := by
  have h₁ := (H.total.pow 2 H.pos).mul H.prefix_cost H.pos
  have h₂ := H.two.mul (H.total.mul H.pair_cost H.pos) H.pos
  exact h₁.add h₂ H.ge

lemma energy :
    initErr P n (scaleWidth P) (z^20) + preErr P n (scaleWidth P) (z^20) +
      16 * (z^20)^2 * P.nearErr n + 3 * z^(-5:ℤ) ≤ z^(-3:ℤ) := by
  have h₁ := H.initial_cost.le_power H.one (-4)
  have h₂ := H.prefix_cost.le_power H.one (-4)
  have h₃ : Major z (16 * (z^20)^2 * P.nearErr n) (-159) :=
    ((H.toSizes.number (by norm_num) (by norm_num)).mul
      ((Major.self H.pos.le 20).pow 2 H.pos) H.pos).mul H.near H.pos
  have h₄ : z^(-5:ℤ) ≤ z^(-4:ℤ) := zpow_le_zpow_right₀ H.one (by decide)
  have h₅ : 6 * z^(-4:ℤ) ≤ z^(-3:ℤ) := by
    have hp := H.pos
    rw [show (-3:ℤ) = 1 + -4 by decide,zpow_add₀ hp.ne',zpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [H.large]) (by positivity)
  linarith only [h₁,h₂,h₃.le_power H.one (-4),h₄,h₅]

end EnergySizes
end GLPrime.Swell
end
end

-- Swell.Movement
section
/-! Uniform bounds on loss in the shear and transport comparisons. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Transport P7.Energy Real
namespace GLPrime.Swell

variable {P : Plan} {n : ℕ} {z : ℝ}
namespace Sizes
variable (H : Sizes P n z)
include H

lemma approx : Major z (Transport.err P n) (-52) := by
  have h₂ : z^(-1:ℤ) ≤ Real.log 2 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [zpow_neg_one]
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) H.ge
    rw [one_div] at e
    exact e.trans (by linarith)
  have hr := (H.cap.div h₂ H.pos).div (b:=380) (by simpa using H.score) H.pos
  exact H.two.mul (H.two.mul (hr.sqrt H.one (-54)) H.pos) H.pos

lemma within :
    z^(-26:ℤ) ≤ z^(-5:ℤ) / (8*z^20) := by
  rw [show (-26:ℤ) = -5-21 by decide,zpow_sub₀ H.pos.ne',zpow_ofNat]
  have hp := H.pos
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ z 20,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [H.large]) (by positivity)

lemma near_bound :
    2*z^20 * P.nearErr n + 2 * Transport.err P n ≤ z^(-5:ℤ) / (8*z^20) := by
  have h := ((H.two.mul (Major.self H.pos.le 20) H.pos).mul H.near H.pos).add
    (H.two.mul H.approx H.pos) H.ge
  exact (h.le_power H.one (-26)).trans H.within

lemma grid_error : Major z (grid P (Arch.coords P.E) n).deficit (-379) := by
  rw [Cube.Grid.deficit,Fintype.card_fin]
  have hu : z^(380:ℤ) ≤ 2 * (⌈P.score n⌉₊:ℝ) + 1 := by
    rw [zpow_ofNat]
    linarith [H.score,P.score_pos n,Nat.le_ceil (P.score n)]
  exact (Major.small (by positivity) H.field).div hu H.pos

lemma rounded : Major z ((⌈P.score n⌉₊:ℝ)/(P.score n * P.B n)) (-199) := by
  have hn : (⌈P.score n⌉₊:ℝ) / P.score n ≤ 2 :=
    (div_le_iff₀ (P.score_pos n)).mpr (by
      linarith [P.score_ge n,Nat.ceil_lt_add_one (P.score_pos n).le])
  rw [← div_div]
  exact (H.two.sub (div_nonneg (Nat.cast_nonneg _) (P.score_pos n).le) hn).div
    (b:=200) (by simpa using H.lower) H.pos

lemma truncated :
    P.nearErr n < 1/2 := by
  rw [Plan.nearErr,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num)
    (by linarith [(le_self_pow₀ H.one (by decide : 200 ≠ 0)).trans H.lower,H.large])

lemma big : z ≤ P.B n := (le_self_pow₀ H.one (by decide : 200 ≠ 0)).trans H.lower

end Sizes

namespace EnergySizes
variable (H : EnergySizes P n z)
include H

lemma moves :
    Major z (movement P (Arch.coords P.E) (z^20) n) (-175) := by
  have e :
      movement P (Arch.coords P.E) (z^20) n =
        40*z^20 * deg P.E * 4 * ‖(Arch.coords P.E).toContinuousLinearMap‖ *
          ((⌈P.score n⌉₊:ℝ)/(P.score n*P.B n)) := by
    simp only [movement,Cube.Grid.lip,grid,Fintype.card_fin]
    rw [div_eq_mul_inv,← P.farErr_vel]
    ring
  rw [e]
  have a := (H.toSizes.number (x:=40) (by norm_num) (by norm_num)).mul
    (Major.self H.pos.le 20) H.pos
  have b := a.mul (Major.small (Nat.cast_nonneg _) H.field) H.pos
  have d := b.mul (H.toSizes.number (x:=4) (by norm_num) (by norm_num)) H.pos
  exact (d.mul (Major.small (norm_nonneg _) H.chart) H.pos).mul H.rounded H.pos

lemma transport :
    Transport.bound P (Arch.coords P.E) (z^20) n ≤ z^(-5:ℤ) / (8*z^20) := by
  have a := ((H.two.mul (Major.self H.pos.le 20) H.pos).mul H.grid_error H.pos).add
    H.approx H.ge
  have b := (H.two.mul a H.pos).add H.moves H.ge
  exact ((H.u.mul b H.pos).le_power H.one (-26)).trans H.within

lemma separate (good : P.Good n) (far : P.farErr n ≤ 1) (hσ : P.σ = 1/4)
    (pay : (P.r * P.kappa + 1/32) * P.score n ≤ ∑ i, (P.e n i:ℝ)) :
    Separation P n (scaleWidth P) (z^20) (z^(-5:ℤ)) := by
  have hb := H.pay_width hσ
  have hp : (0:ℝ) < P.b n := lt_of_lt_of_le (div_pos (P.score_pos _) (by norm_num)) hb
  exact ⟨good,pow_pos H.pos _,Nat.cast_pos.mp hp,H.truncated,H.near_bound,
    H.reverse.trans H.big,far,H.transport,H.energy.trans_lt
      (finite_gap H.large H.sides pay hb H.fraction.le)⟩

end EnergySizes
end GLPrime.Swell
end
end

-- Swell.Space
section
/-! Scale separation sufficient for the two graphs. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real

namespace GLPrime.Swell

structure Ample (P : Plan) (n : ℕ) (z C : ℝ) : Prop extends EnergySizes P n z where
  slack : P.slack ≤ z
  basis : (∑ i, ‖embed (intBasis P.E i)‖) + 1 ≤ z
  lowC : exp (z^4) ≤ C
  highC : C^10 ≤ P.B n
  middle : P.B n ^ (100*z) ≤ P.R n
  outer : P.R n ^ 64 ≤ P.X n
  shape : P.R n = P.X n ^ P.a
  equal : P.θ = P.a

namespace Ample
variable {P : Plan} {n : ℕ} {z C c : ℝ}
variable (H : Ample P n z C)
include H

lemma fourth : z^4 ≤ C := (Real.add_one_le_exp (z^4) |>.trans H.lowC) |>
  (fun h => by linarith)

lemma z_le : z ≤ C := (le_self_pow₀ H.one (by decide : 4 ≠ 0)).trans H.fourth
lemma eight : 8 ≤ C := by linarith [H.large,H.z_le]
lemma cpos : 0 < C := by linarith [H.eight]
lemma cone : 1 ≤ C := by linarith [H.eight]
lemma cB : C ≤ P.B n :=
  (le_self_pow₀ H.cone (by decide : 10 ≠ 0)).trans H.highC
lemma r_le : (P.r:ℝ) ≤ z := H.r.le.trans_eq (zpow_one z)
lemma u_le : (P.u:ℝ) ≤ z := H.u.le.trans_eq (zpow_one z)
lemma strength (j : NumberField.InfinitePlace P.E) : P.α j ≤ z :=
  by linarith [P.K_bound j,H.width]

lemma powR {y : ℝ} (e : y ≤ 100*z) : P.B n ^ y ≤ P.R n :=
  (rpow_le_rpow_of_exponent_le (P.one_le_B _) e).trans H.middle

lemma natR (j : ℕ) (hj : (j:ℝ) ≤ 100*z) : P.B n ^ j ≤ P.R n := by
  rw [← rpow_natCast]
  exact H.powR hj

lemma natX (j : ℕ) (hj : j ≤ 64 := by decide) : P.R n ^ j ≤ P.X n :=
  (pow_le_pow_right₀ (P.R_ge _) hj).trans H.outer

lemma rX : P.R n ≤ P.X n := (pow_one _).symm.le.trans (H.natX 1)

lemma bR : P.B n ≤ P.R n :=
  (pow_one _).symm.le.trans (H.natR 1 (by push_cast;linarith [H.large]))

lemma bX : P.B n ≤ P.X n := H.bR.trans H.rX
lemma r4 : 4 ≤ P.R n := by linarith [H.large,H.big,H.bR]
lemma x4 : 4 ≤ P.X n := by linarith [H.r4,H.rX]

lemma poly (m : ℕ) (hm : m ≤ 4 := by decide) : z^m ≤ C :=
  (pow_le_pow_right₀ H.one hm).trans H.fourth

lemma double : 2*z ≤ C :=
  (by nlinarith [H.ge] : 2*z ≤ z^2).trans (H.poly 2)

lemma cube : 4*z^2 ≤ C := by
  have hh : 4 ≤ z^2 := by nlinarith [H.ge]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg z)).trans
    (by rw [← pow_add]; exact H.poly 4)

lemma rC : (P.r:ℝ)+2 ≤ C := by linarith [H.r_le,H.ge,H.double]

lemma band :
    Band (P.R n) (nearL P n) (P.X n) C ∧ Band (P.R n) (P.X n) (P.X n) C := by
  have hu : nearL P n ≤ P.X n := by
    rw [nearL]
    exact (mul_le_mul_of_nonneg_left (H.natR 10 (by norm_num;linarith [H.large]))
      (P.R_pos _).le).trans ((sq _).symm.le.trans (H.natX 2))
  have hl : C^3 < nearL P n := by
    rw [nearL]
    exact (pow_lt_pow_right₀ (by linarith [H.eight] : 1 < C) (by decide : 3 < 10)).trans_le
      (H.highC.trans ((le_self_pow₀ (P.one_le_B _) (by decide : 10 ≠ 0)).trans
        (le_mul_of_one_le_left (by have := P.B_pos n;positivity) (P.R_ge _))))
  exact ⟨⟨H.eight,H.r4,hl,hu⟩,⟨H.eight,H.r4,hl.trans_le hu,le_rfl⟩⟩

lemma grid_space (hc : 1 ≤ c) (hc' : c ≤ z) :
    Graph.Grid.Space P.u ((P.r:ℝ)+2) c (3*c) C := by
  have hz := H.pos
  have h₁ : 3*c + 2*(3*c)*((P.r:ℝ)+2) ≤ 3*z+2*(3*z)*(2*z) := by
    have : 0 ≤ c := by linarith
    have : (P.r:ℝ)+2 ≤ 2*z := by linarith [H.r_le,H.ge]
    gcongr
  have h₂ : z + (3*c+2*(3*c)*((P.r:ℝ)+2)) ≤ z^4 := by
    have hv := mul_le_mul_of_nonneg_right (show 16 ≤ z by linarith [H.large]) (sq_nonneg z)
    have ht : z^3 ≤ z^4 := pow_le_pow_right₀ H.one (by decide)
    nlinarith [H.ge]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [H.cube,H.ge]
  · have hv : 2 ≤ exp z := by linarith [Real.add_one_le_exp z,H.ge]
    exact (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans
      (by rw [← exp_add];exact (exp_le_exp.mpr h₂).trans H.lowC)
  · refine Real.sqrt_le_iff.mpr ⟨H.cpos.le,?_⟩
    have hl : (P.u:ℝ)*c^2 ≤ z*z^2 :=
      mul_le_mul H.u_le (pow_le_pow_left₀ (by linarith) hc' _) (sq_nonneg _) hz.le
    have : z^3 ≤ C := H.poly 3
    nlinarith [H.eight]
  · have hl : (P.u:ℝ)*(2*c+2*(3*c)) ≤ z*(2*z+2*(3*z)) :=
      mul_le_mul H.u_le (by linarith) (by linarith) hz.le
    have ht := mul_le_mul_of_nonneg_right (show 12 ≤ z by linarith [H.large]) (sq_nonneg z)
    nlinarith [H.ge,H.poly 3]

end Ample
end GLPrime.Swell
end
end

-- Swell.Layout
section
/-! Enough precision for sampling and the inverse shear. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real
namespace GLPrime.Swell.Ample
variable {P : Plan} {n : ℕ} {z C c d : ℝ}
variable (H : Ample P n z C)
include H

lemma cX : C ≤ P.X n := H.cB.trans H.bX
lemma cR : C ≤ P.R n := H.cB.trans H.bR
lemma sB : P.slack ≤ P.B n := H.slack.trans H.big
lemma sX : P.slack ≤ P.X n := H.sB.trans H.bX
lemma x16 : 16 ≤ P.X n := by linarith [H.bX,H.big,H.large]
lemma s0 : 0 < P.slack := zero_lt_one.trans_le P.slack_ge

lemma xK {j : ℕ} (hj : j ≤ 8) : P.X n ^ j ≤ P.X n ^ P.K := by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (P.one_le_X n) ((Nat.cast_le.mpr hj).trans
    (by norm_num;exact P.K_ge))

lemma fine : 2 * (P.X n ^ P.K)^3 ≤ P.X n ^ C := by
  have hx := P.X_pos n
  have h₁ : 1 + P.K*3 ≤ C := by nlinarith [H.width,H.cube,H.ge]
  rw [← rpow_mul_natCast hx.le]
  refine (mul_le_mul_of_nonneg_right (by linarith [H.x4] : 2 ≤ P.X n)
    (by positivity)).trans ?_
  exact le_trans (by rw [rpow_add hx,rpow_one];norm_num :
    P.X n * P.X n ^ (P.K * (3:ℕ)) ≤ P.X n ^ (1 + P.K*3))
    (rpow_le_rpow_of_exponent_le (P.one_le_X n) h₁)

lemma lip (hc : 0 ≤ c) (hc' : c ≤ z) :
    c * (√(P.R n) * P.R n) ≤ P.X n ^ P.K := by
  have hr := P.R_pos n
  have hx := P.X_pos n
  have h := (sqrt_le_self_iff.mpr (Or.inr (P.R_ge n))).trans H.rX
  exact (mul_le_mul (hc'.trans (H.z_le.trans H.cX))
    (mul_le_mul h H.rX hr.le hx.le) (by positivity) hx.le).trans
      ((by ring : P.X n * (P.X n * P.X n) = P.X n ^ 3).le.trans (H.xK (by decide)))

omit H in
private lemma mesh {X T C R W a : ℝ}
    (hx : 16 ≤ X) (hc : 0 ≤ C) (hc' : C ≤ X) (ha : 0 ≤ a) (ha' : a ≤ X)
    (hw : 0 ≤ W) (hw' : W ≤ X) (hr : 0 < R) (hr' : R ≤ X)
    (ht : X^6 ≤ T) :
    (a * (2*W*T) * (C*X)*2)*2 * (1/T^3) ≤ (1/2) / R := by
  have hp : 1 ≤ X := by linarith
  have hu : 0 < X := by linarith
  have hv : 0 < T := lt_of_lt_of_le (by positivity) ht
  have e : 16 * a * W * C * X * R ≤ T^2 := by
    calc
      _ ≤ X * X * X * X * X * X := by gcongr
      _ = X^6 := by ring
      _ ≤ T^2 := ht.trans (le_self_pow₀ ((one_le_pow₀ hp).trans ht) (by decide))
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) hr]
  linarith only [mul_le_mul_of_nonneg_right e hv.le]

lemma recipe (hc : 1 ≤ c) (hc' : c ≤ z) :
    Recipe P n (3*c) c C := by
  have hs := H.grid_space hc hc'
  refine ⟨hc,by linarith,hs,H.band.1,H.band.2,H.lip (by linarith) hc',H.fine,?_⟩
  exact mesh H.x16 H.cpos.le H.cX (by positivity) (H.rC.trans H.cX)
    (by linarith) (hs.width.trans H.cX) (P.R_pos n) H.rX (H.xK (by decide))

lemma digits : (P.slack * P.X n ^ (-P.K)) * (C*P.X n)^2 < 1 := by
  have hu := P.X_pos n
  have hs := H.s0
  have hc := H.cpos
  rw [rpow_neg hu.le,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_lt_one (rpow_pos_of_pos hu _)]
  calc
    _ ≤ P.X n * (P.X n * P.X n)^2 := by
      gcongr
      · exact H.sX
      · exact H.cX
    _ = P.X n ^ 5 := by ring
    _ < P.X n ^ 6 := pow_lt_pow_right₀ (P.one_lt_X _) (by decide)
    _ ≤ _ := H.xK (by decide)

lemma good : P.Good n := by
  have b := H.big
  have hr := H.r_le.trans b
  have hu := H.u_le.trans b
  have hs := H.sB
  refine ⟨by linarith [H.large],H.apron.trans b,hr,hu,
    (P.main_inv n).trans hs,fun j => (P.row_inv n j).trans hs,?_⟩
  refine (P.unit_inv n).trans ?_
  have hx := P.X_pos n
  rw [rpow_sub hx,rpow_one,← mul_div_assoc,div_le_one (rpow_pos_of_pos hx _)]
  exact (mul_le_mul_of_nonneg_right H.sX hx.le).trans
    ((sq _).symm.le.trans (H.xK (by decide)))

end GLPrime.Swell.Ample
end
end

-- Swell.Bands
section
/-! Pointwise versions of the two graph budgets in OpenAI math 0364b3e06d. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real
namespace GLPrime.Swell.Ample
variable {P : Plan} {n : ℕ} {z C c d : ℝ}
variable (H : Ample P n z C)
include H

lemma far_height : 1 ≤ farH P n ∧ √(P.R n) * √(P.X n) ≤ 2 * farH P n := by
  let T := √(P.R n)*√(P.X n)
  have hk : P.B n * nearH P n ≤ T := by
    rw [nearH_mul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H.band.1.upper) (sqrt_nonneg _)
  have hs : 2 * nearH P n ≤ T :=
    (mul_le_mul_of_nonneg_right (P.B_ge n) (nearH_pos P n).le).trans hk
  have hl : T ≤ farH P n + nearH P n := by
    have h : T/nearH P n < (copies P n:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (nearH_pos ..),add_mul,one_mul] at h
    exact h.le
  change 1 ≤ farH P n ∧ T ≤ 2 * farH P n
  constructor <;> linarith only [hl,hs,nearH_ge P n]

lemma far_err : P.farErr n ≤ 1 := by
  have hb := P.B_pos n
  have hr := P.R_pos n
  have hx := P.X_pos n
  rw [Plan.farErr, ← le_div_iff₀' (by positivity : 0 < P.B n^2),
    Real.sqrt_le_iff,div_pow,one_pow]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ hx (by positivity),one_mul,← pow_mul]
  exact (mul_le_mul_of_nonneg_left (H.natR 4 (by push_cast;linarith [H.large])) hr.le).trans
    ((sq _).symm.le.trans (H.natX 2))

lemma log_cost : log C + log P.q ≤ C^2 := by
  nlinarith [log_le_self H.cpos.le,H.base,H.z_le,H.eight]

lemma log_width : log (C*P.X n) ≤ C^2 * P.B n := by
  rw [log_mul H.cpos.ne' (P.X_pos n).ne']
  have h := mul_le_mul_of_nonneg_right H.log_cost (P.B_pos n).le
  rw [add_mul] at h
  exact (add_le_add (le_mul_of_one_le_right (log_nonneg H.cone) (P.one_le_B n))
    (CurveBSD.BSD.P7.Plan.log_le P n)).trans h

lemma near_count : C * P.B n ≤ √(nearL P n) := by
  have hb := P.B_pos n
  rw [Real.le_sqrt (mul_nonneg H.cpos.le hb.le) (H.band.1.l0.le)]
  refine (pow_le_pow_left₀ (mul_nonneg H.cpos.le hb.le)
    (mul_le_mul_of_nonneg_right H.cB hb.le) _).trans ?_
  rw [← sq,← pow_mul,nearL]
  exact (pow_le_pow_right₀ (P.one_le_B _) (by decide : 2*2 ≤ 10)).trans
    (le_mul_of_one_le_left (by positivity) (P.R_ge _))

lemma budgets :
    Budget (P.R n) (nearL P n) (P.X n) C (C^2*P.B n) (nearH P n) (P.nearErr n) ∧
    Budget (P.R n) (P.X n) (P.X n) C (C^2*P.B n) (farH P n) (P.farErr n) := by
  have hb := H.band
  have hfar := H.far_height
  have hB : 200*C^2*C^4 ≤ P.B n := by
    have hc : 200 ≤ C := by linarith [H.z_le,H.large]
    have hu := H.cpos
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (show 0 ≤ C^4 by positivity)).trans ?_
    exact (by ring : C*C^2*C^4 = C^7).le.trans
      ((pow_le_pow_right₀ H.cone (by decide : 7 ≤ 10)).trans H.highC)
  have hn : P.nearErr n ≤ 1 := H.truncated.le.trans (by norm_num)
  have hf := H.far_err
  have hl := H.log_width
  have hk := one_le_pow₀ H.cone (n:=2)
  have : 1 ≤ C^2*P.B n := one_le_mul_of_one_le_of_one_le hk (P.one_le_B n)
  refine ⟨⟨hb.1, this, (log_le_log (mul_pos hb.1.c0 hb.1.l0)
    (mul_le_mul_of_nonneg_left hb.1.upper hb.1.c0.le)).trans hl,
    nearH_ge .., nearH_le .., ?_, hn⟩,
    ⟨hb.2, this, hl, hfar.1, farH_le .., ?_, hf⟩⟩
  · have := P.B_pos n
    have := P.R_pos n
    rw [nearH, Plan.nearErr]
    field_simp
    linarith only [hB, P.B_pos n, le_self_pow₀ (P.one_le_B n) (by decide : 2 ≠ 0)]
  · have := P.B_pos n
    have := P.R_pos n
    have := P.X_pos n
    rw [Plan.farErr, sqrt_div (P.R_pos n).le,
      div_le_iff₀ (zero_lt_one.trans_le hfar.1)]
    calc
      _ = (200*C^2*C^4) * (P.B n * P.R n / 200) := by ring
      _ ≤ P.B n * (P.B n * P.R n / 200) := by gcongr
      _ = (P.B n^2 * (√(P.R n) / √(P.X n))/100) * (√(P.R n) * √(P.X n) / 2) := by
        field_simp
        rw [sq_sqrt (P.R_pos n).le]
        ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀' (by norm_num)).mpr hfar.2

end GLPrime.Swell.Ample
end
end

-- Swell.Gains
section
/-! Quantitative control of shear errors and archimedean periods. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real
namespace GLPrime.Swell.Ample
variable {P : Plan} {n : ℕ} {z C c d : ℝ}
variable (H : Ample P n z C)
include H

lemma cmaj : Major (P.B n) C 1 := .small H.cpos.le H.cB
lemma smaj : Major (P.B n) P.slack 1 := .small H.s0.le H.sB
lemma coef {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1024) : Major (P.B n) x 1 :=
  .small ha (hb.trans (H.large.trans H.big))

lemma power {x y t : ℝ} {j k : ℤ} (hx : Major (P.B n) x j) (hy : Major (P.B n) y k)
    (ht : 0 ≤ t) (hu : t ≤ z) (hj : j ≤ 8 := by decide) (hk : k ≤ 12 := by decide) :
    x * y^t ≤ P.R n := by
  have hp := P.B_pos n
  have hb := P.one_le_B n
  have x₁ : x ≤ P.B n ^ (8:ℝ) := by simpa using hx.le_power hb 8 hj
  have y₁ : y ≤ P.B n ^ (12:ℝ) := by simpa using hy.le_power hb 12 hk
  refine (mul_le_mul x₁ (rpow_le_rpow hy.nonneg y₁ ht)
    (rpow_nonneg hy.nonneg _) (rpow_nonneg hp.le _)).trans ?_
  rw [← rpow_mul hp.le,← rpow_add hp]
  exact H.powR (by linarith [H.ge])

lemma core {y t : ℝ} {k : ℤ} (hy : Major (P.B n) y k)
    (ht : 0 ≤ t) (hu : t ≤ z) (hk : k ≤ 12 := by decide) :
    C * P.slack * y^t ≤ P.R n :=
  H.power (H.cmaj.mul H.smaj (P.B_pos _)) hy ht hu (by decide) hk

lemma tilt : C*P.B n^10+1 ≤ P.B n^11 := by
  have hc : C+1 ≤ P.B n := by
    have h₂ : C^2 ≤ P.B n :=
      (pow_le_pow_right₀ H.cone (by decide : 2 ≤ 10)).trans H.highC
    nlinarith [H.eight]
  have h := mul_le_mul_of_nonneg_right hc (pow_nonneg (P.B_pos n).le 10)
  rw [pow_succ _ 10]
  linarith only [h,one_le_pow₀ (P.one_le_B n) (n:=10)]

lemma packet : Major (P.B n) (P.B n^11+1+1) 12 := by
  have hx : 3 ≤ P.B n := by linarith [H.large,H.big]
  have hu := P.B_pos n
  refine ⟨by positivity,?_⟩
  rw [zpow_ofNat, pow_succ _ 11]
  have h := mul_le_mul_of_nonneg_left hx (pow_nonneg hu.le 11)
  linarith only [h,one_le_pow₀ (P.one_le_B n) (n:=11)]

lemma shear_err :
    C*P.X n * (1/P.X n^6 + 1/P.X n^6) * (P.B n^11+1+1)^P.u *
      (P.slack * P.X n) ≤ 1 := by
  have hx := P.X_pos n
  have k := H.power ((H.coef (x:=2) (by norm_num) (by norm_num)).mul
    (H.cmaj.mul H.smaj (P.B_pos _)) (P.B_pos _)) H.packet (Nat.cast_nonneg _) H.u_le
  rw [rpow_natCast] at k
  have h := k.trans (H.rX.trans (le_self_pow₀ (P.one_le_X _) (by decide : 4 ≠ 0)))
  field_simp
  linarith only [h]

lemma size_err (j : NumberField.InfinitePlace P.E) :
    C * (C*nearL P n)^P.α j * (P.slack * P.X n ^ (-P.κ j)) ≤ 1 := by
  have hx := P.X_pos n
  have hr := P.R_pos n
  have hb := P.B_pos n
  have hc := H.cpos
  have h := H.core (H.cmaj.mul (Major.self hb.le 10) hb) (P.α_nonneg j) (H.strength j)
  rw [Plan.κ,H.equal,rpow_neg hx.le,rpow_add hx,rpow_mul hx.le,← H.shape,nearL]
  rw [show C*(P.R n*P.B n^10) = C*P.B n^10*P.R n by ring,
    mul_rpow (by positivity) hr.le]
  field_simp
  linarith only [h]

lemma gains : Gains P n C := ⟨H.cB,H.tilt,H.shear_err,H.size_err⟩

lemma period (j : NumberField.InfinitePlace P.E) :
    C * (C*P.X n)^P.α j * (P.slack * P.X n ^ (1-P.K)) ≤ 1/P.X n^2 := by
  have hx := P.X_pos n
  have hc := H.cpos
  have hs := H.s0
  have h := (H.core H.cmaj (P.α_nonneg j) (H.strength j)).trans H.rX
  rw [mul_rpow hc.le hx.le,mul_mul_mul_comm,mul_assoc (C^P.α j),
    ← rpow_add hx,← mul_assoc]
  calc
    _ ≤ P.X n * P.X n ^ (P.α j + (1-P.K)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = P.X n ^ (1+(P.α j+(1-P.K))) := by rw [rpow_add hx 1,rpow_one]
    _ ≤ P.X n ^ (-(2:ℝ)) :=
      rpow_le_rpow_of_exponent_le (P.one_le_X n) (by linarith [P.K_bound j])
    _ = _ := by rw [rpow_neg hx.le,rpow_two,one_div]

end GLPrime.Swell.Ample
end
end

-- Swell.Strong
section
/-! The cost of the active row and its error in the archimedean sampling model. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real
namespace GLPrime.Swell.Ample
variable {P : Plan} {n : ℕ} {z C c d : ℝ}
variable (H : Ample P n z C)
include H

lemma scaled_err (hd : 1 ≤ d) (hu : d ≤ C) :
    P.X n ^ (-(P.α P.star - 1/8)) * Layout.err P n d C ≤ P.X n ^ (-(2:ℝ)) := by
  have hx := P.X_pos n
  have hc := H.cpos
  have hb := P.B_pos n
  have hm := H.coef (x:=log 4) (log_nonneg (by norm_num))
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
  have ht : Major (P.B n) d 1 := H.cmaj.sub (by linarith) hu
  have hz := (H.power ((hm.mul (H.cmaj.pow 2 hb) hb).mul (ht.pow 2 hb) hb)
    H.cmaj (P.α_nonneg P.star) (H.strength P.star)).trans H.rX
  calc
    _ = (log 4*C^2*d^2*C^P.α P.star) *
        P.X n ^ (-(P.α P.star - 1/8) + P.α P.star + (1/2:ℝ) + 1 + -P.K) := by
      rw [Layout.err,mul_rpow hc.le hx.le,sqrt_eq_rpow, rpow_add hx _ (-P.K),
        rpow_add hx _ 1, rpow_add hx _ (1/2),rpow_add hx _ (P.α P.star),
        rpow_one,rpow_neg hx.le P.K]
      field_simp
    _ ≤ P.X n * P.X n ^ (-(P.α P.star - 1/8) + P.α P.star + (1/2:ℝ) + 1 + -P.K) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ _ := by
      conv_lhs => lhs;rw [← rpow_one (P.X n)]
      rw [← rpow_add hx]
      exact rpow_le_rpow_of_exponent_le (P.one_le_X n) (by linarith [P.K_ge])

omit H in
lemma fee_small {i : Fin P.u} (he : (P.e n i:ℝ) ≤ 1/8 * P.score n) :
    P.fee n i ≤ P.X n ^ (1/8:ℝ) := by
  have hp := zero_lt_one.trans P.one_lt_real
  have hx := P.X_pos n
  rw [Plan.fee,← log_le_log_iff (by positivity) (by positivity),
    log_rpow hp,log_rpow hx,← P.score_mul n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_self (Nat.cast_nonneg _) P.d_ge).trans he)
    P.log_pos.le

lemma room_for_speed : P.R n * P.X n ^ (1/4:ℝ) ≤ √(P.X n / P.R n) := by
  have hx := P.X_pos n
  have hr := P.R_pos n
  have hr' : (P.R n)^3 ≤ P.X n ^ (1/2:ℝ) := by
    rw [← sqrt_eq_rpow,Real.le_sqrt (by positivity) hx.le,← pow_mul]
    exact H.natX _
  rw [Real.le_sqrt (by positivity) (by positivity),le_div_iff₀ hr,mul_pow,
    ← rpow_mul_natCast hx.le,show (1/4:ℝ)*(↑(2:ℕ))=1/2 by norm_num]
  calc
    _ = P.R n ^ 3 * P.X n ^ (1/2:ℝ) := by ring
    _ ≤ P.X n ^ (1/2:ℝ) * P.X n ^ (1/2:ℝ) := by gcongr
    _ = P.X n := by rw [← rpow_add hx];norm_num

lemma speed {i : Fin P.u} (he : (P.e n i:ℝ) ≤ 1/8 * P.score n) :
    overhead P C * P.X n ^ P.α P.star * P.fee n i *
      ((P.X n)^(-(P.α P.star - 1/8)) * C) ≤ P.vel n := by
  have hx := P.X_pos n
  have hc := H.cpos
  have hs := H.s0
  have hb := P.B_pos n
  have hq := P.score_pos n
  have ho := overhead_pos P hc
  have hm : Major (P.B n) (P.score n) 1 := .small hq.le (P.score_le n)
  have hk := H.power ((((H.smaj.mul (H.cmaj.pow 2 hb) hb).mul hm hb).mul
      (Major.self hb.le 3) hb)) H.cmaj (P.α_nonneg P.star) (H.strength P.star)
  rw [Plan.vel,le_div_iff₀ (by positivity)]
  calc
    _ ≤ overhead P C * P.X n ^ P.α P.star * P.X n ^ (1/8:ℝ) *
        ((P.X n)^(-(P.α P.star - 1/8)) * C) * (P.score n * P.B n ^ 3) := by
      have : 0 < P.fee n i := zero_lt_one.trans_le (P.fee_ge n i)
      gcongr
      exact fee_small he
    _ = (P.slack*C^2*P.score n*P.B n^3*C^P.α P.star) * P.X n ^ (1/4:ℝ) := by
      rw [overhead,show (1/4:ℝ) = P.α P.star+1/8+(-(P.α P.star-1/8)) by ring,
        rpow_add hx _ (-(P.α P.star-1/8)), rpow_add hx (P.α P.star)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hk (by positivity)).trans H.room_for_speed

lemma strong (hd : 1 ≤ d) (hu : 1+d ≤ C) {u : Fin P.u → ℝ}
    (ha : ∀ i, 0 < P.e n i → 0 < u i)
    (he : ∀ i, 0 < P.e n i → (P.e n i:ℝ) ≤ 1/8 * P.score n) :
    Strong P n d C u (fun _ => P.α P.star - 1/8) := by
  refine ⟨ha,?_,fun i hi => H.speed (he i hi)⟩
  intro i hi
  have hx := P.X_pos n
  have hc := H.cpos
  refine (add_le_add (H.scaled_err hd (by linarith : d ≤ C)) le_rfl).trans ?_
  rw [rpow_neg hx.le,rpow_two,← one_add_mul,← div_eq_mul_inv]
  have := zero_lt_one.trans P.one_lt_real
  gcongr
  exact P.pow_b_le n

end GLPrime.Swell.Ample
end
end

-- Swell.Badges
section
/-! Numerical clearance on scales with one funded row. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph P7.Arch Real
namespace GLPrime.Swell.Ample
variable {P : Plan} {n : ℕ} {z C c d : ℝ}
variable (H : Ample P n z C)
include H

variable {A K : ℝ}

lemma energy_cost (hk : 0 < K) (hkz : K ≤ z) (hd : 1 ≤ d) (hu : d ≤ C) :
    K*(d+log 3+C*log P.q) ≤ C^2 := by
  have hz := H.pos
  have hc := H.cpos
  have hq := P.log_pos
  have ht : log 3 ≤ C := by
    linarith [H.eight,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  calc
    _ ≤ z*(C+C+C*z) := by
      have hl := H.base
      have hd0 : 0 ≤ d := by linarith
      have h3 := log_nonneg (by norm_num : 1 ≤ (3:ℝ))
      gcongr
    _ = (2*z+z^2)*C := by ring
    _ ≤ C^2 := by
      rw [sq C]
      exact mul_le_mul_of_nonneg_right (by nlinarith [H.cube,H.ge]) hc.le

lemma numerical (ha : A ≤ z) (hk : 0 < K) (hkz : K ≤ z) (hd : 1 ≤ d) (hu : d ≤ C) :
    Numerical P n d C A K (C^2) := by
  have hx := P.X_pos n
  have hb := P.B_pos n
  have hc := H.cpos
  have hz := H.pos
  have hs := H.s0
  have h2 : C^2 ≤ P.B n :=
    (pow_le_pow_right₀ H.cone (by decide : 2 ≤ 10)).trans H.highC
  refine ⟨hu,H.eight,?_,H.energy_cost hk hkz hd hu,?_,H.digits,
    (mul_le_mul_of_nonneg_right hu hb.le).trans H.near_count,
    H.budgets.1,H.budgets.2,H.gains,H.period,?_,?_⟩
  · nlinarith [log_le_sub_one_of_pos hc,H.eight,H.base,H.z_le]
  · exact (ha.trans H.z_le).trans ((le_self_pow₀ H.cone (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg C) (P.one_le_B n)))
  · have h := (mul_le_mul_of_nonneg_right (H.basis.trans H.z_le) hc.le).trans
      ((sq C).symm.le.trans (h2.trans H.bX))
    field_simp
    exact h
  · have h₁ := H.u_le.trans H.z_le
    have h₂ := H.slack.trans H.z_le
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hc.le) h₂ hs.le (by positivity)).trans
      (by rw [← sq,← pow_succ]
          exact (pow_le_pow_right₀ H.cone (by decide : 2+1 ≤ 10)).trans H.highC)

lemma pay (hκ : P.r * P.kappa + 1/16 ≤ 1/8)
    (ht : (∑ i, (P.e n i:ℝ)) = (⌊1/8 * P.score n⌋₊:ℝ)) :
    (P.r * P.kappa + 1/32) * P.score n ≤ ∑ i, (P.e n i:ℝ) := by
  have hl : z ≤ P.score n := (le_self_pow₀ H.one (by decide : 380 ≠ 0)).trans H.score
  rw [ht]
  linarith [mul_le_mul_of_nonneg_right hκ (P.score_pos n).le,
    Nat.lt_floor_add_one (1/8 * P.score n),H.large]

lemma clearance (ha : A ≤ z) (hk : 0 < K) (hkz : K ≤ z)
    (hc : 1 ≤ c) (hc' : c ≤ z) (hd : c ≤ d) (hu : 1+d ≤ C)
    (hσ : P.σ = 1/4) (hκ : P.r * P.kappa + 1/16 ≤ 1/8)
    (ht : (∑ i, (P.e n i:ℝ)) = (⌊1/8 * P.score n⌋₊:ℝ))
    {u : Fin P.u → ℝ} (hw : ∀ i, 0 < P.e n i → 0 < u i)
    (he : ∀ i, 0 < P.e n i → (P.e n i:ℝ) ≤ 1/8 * P.score n) :
    Clearance P n c d C A K (C^2) (3*c) (z^20) (z^(-5:ℤ)) u
      (fun _ => P.α P.star - 1/8) :=
  ⟨hd,H.recipe hc hc',H.numerical ha hk hkz (hc.trans hd) (by linarith),
    H.separate H.good H.far_err hσ (H.pay hκ ht),H.strong (hc.trans hd) hu hw he⟩

end GLPrime.Swell.Ample
end
end

end Ogp01AnglesTypicalProof
