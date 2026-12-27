import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFinalCost
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneLoss
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 03d13468acce76381a1b53d26b7c9a3f2d86f605
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.ColumnLoss -/
section
/-! # Absorbing all logarithms and the number of admissible contents uniformly -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

open FreeNumerator (Scale)

theorem fee_bound {m : ℕ} [NeZero m] (hs : Scale Y V) (hm : (m:ℝ) ≤ Y^15) :
    Sampling.Arc.fee m ≤ 40 * V := by
  have ht := Real.log_le_log (by exact_mod_cast NeZero.pos m : (0:ℝ)< m) hm
  rw [Real.log_pow] at ht
  norm_num at ht
  unfold Sampling.Arc.fee
  linarith [hs.one,hs.log]

theorem limit_bound (hs : Scale Y V) : overhead (limit Y) ≤ 40*V := by
  have hh := one_le_pow₀ (n := 12) hs.xone
  have hy := hs.xpos
  apply fee_bound hs
  unfold limit
  push_cast
  calc
    _ ≤ 5*Y^12 := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Y^12)]
    _ ≤ Y^3*Y^12 :=
      mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 2^3).trans
        (pow_le_pow_left₀ (by norm_num) hs.base _)) (by positivity)
    _ = _ := by ring

/-- A single implicit constant suffices simultaneously for all H, all
allowed prime fields, all coefficients, all supports and all contents. -/
theorem finite_uniform (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y H U : ℝ} {d p : ℕ} [NeZero d] [Fact p.Prime] {D : ℤ}
      {F : Finset Face} {Q : Quad p} {g : Residue d → Residue d → ℂ},
      Input Y H U F Q D g → F.card ≤ J →
      ‖columnSum (H*Y) F Q D g‖ ≤ C * Y^ε * rate Y U := by
  obtain ⟨C,hC,hc⟩ := exists_uniform
  let δ := ε/((J+15:ℕ):ℝ)
  obtain ⟨A,hA,hX⟩ := Scale.exists_mul (by unfold δ;positivity : 0 < δ)
  have hc' := coefficient_pos hC J
  have ha := zero_lt_one.trans_le hA
  refine ⟨coefficient C J * (40*A)^(J+15),by positivity,?_⟩
  intro Y H U d p _ _ D F Q g a hj
  have hh := hX Y a.scales.two
  have hy := a.scales.ypos
  have hv : 1 ≤ 40*(A*Y^δ) := by linarith [hh.one]
  have hp : (p:ℝ) ≤ Y^15 := calc
    _ ≤ H*Y := a.prime_upper
    _ ≤ Y*Y := mul_le_mul_of_nonneg_right a.scales.hle hy.le
    _ ≤ Y^15 := by rw [← sq];exact pow_le_pow_right₀ a.scales.base (by decide)
  have hl := hh.divisors (a.divisor_le.trans a.scales.hle)
  refine (a.finite hC hc hv (fee_bound hh hp) (limit_bound hh)
    (hl.trans (by linarith [hh.one])) hj).trans_eq ?_
  rw [← mul_assoc (40:ℝ) A,mul_pow,← Real.rpow_mul_natCast hy.le,
    show δ*((J+15:ℕ):ℝ) = ε by unfold δ;field_simp]
  ring

theorem rate_eq (hy : 0 < Y) (c : ℝ) :
    rate Y (Y^(c/32)) = Y^(2-7*c/32) := by
  rw [rate,← Real.rpow_mul_natCast hy.le,Real.rpow_sub hy,Real.rpow_two,
    show c/32*((7:ℕ):ℝ) = 7*c/32 by norm_num;ring]

theorem weight_eq (hy : 0 < Y) (c : ℝ) :
    Y^(-c) = 1/(Y^(c/32))^32 := by
  rw [← Real.rpow_mul_natCast hy.le,show c/32*((32:ℕ):ℝ) = c by norm_num,
    Real.rpow_neg hy.le,one_div]

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FourOnColumn -/
section
/-! # Lemma 3.1 with the published and improved savings -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def length (v : Point) := √((dot v v:ℤ):ℝ)

theorem euclidean (v : Point) : size v ≤ length v ∧ length v ≤ 2*size v := by
  have hh := size_nonneg v
  refine ⟨?_,?_⟩
  · exact (Real.sqrt_sq hh).symm.le.trans (Real.sqrt_le_sqrt (size_sq_le v))
  · have he := (le_abs_self _).trans (dot_bound (le_refl (size v)) (le_refl (size v)))
    exact (Real.sqrt_le_sqrt (he.trans (by nlinarith [sq_nonneg (size v)] :
      2*size v*size v ≤ (2*size v)^2))).trans_eq (Real.sqrt_sq (by positivity))

variable {F : Finset Face} {g : Residue d → Residue d → ℂ} {G : Forms p}

def mask (F : Finset Face) (g : Residue d → Residue d → ℂ) (v w : Point) :=
  if inside F v w then g (red d v) (red d w) else 0

def lengths (Y H : ℝ) (F : Finset Face) (g : Residue d → Residue d → ℂ) :=
  ∀ v w, mask F g v w ≠ 0 → Y/H ≤ length v ∧ length v ≤ H*Y ∧ length w ≤ H*Y

theorem lengths.confined (hl : lengths Y H F g) (G : Forms p) (D : ℤ) :
    Columns.confined (Y/(2*H)) (H*Y) F G.quad D g := by
  intro v w _ hn
  have hm : mask F g v w ≠ 0 := by
    intro he
    apply hn
    unfold originalValue
    unfold mask at he
    split at he <;> simp_all
  obtain ⟨ha,hb,hc⟩ := hl v w hm
  refine ⟨?_,(euclidean v).1.trans hb,(euclidean w).1.trans hc⟩
  rw [mul_comm (2:ℝ),← div_div,div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  exact ha.trans (euclidean v).2

def sumFour (N : ℝ) (F : Finset Face) (G : Forms p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∑ v ∈ square N, ∑ w ∈ square N with det v w = D,
    mask F g v w * ∏ i, readCentered (G.f i) (G.evaluate i v)

theorem sumFour_eq (N : ℝ) (F : Finset Face) (G : Forms p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :
    sumFour N F G D g = columnSum N F G.quad D g := by
  unfold columnSum inner sumFour
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [originalValue,mask,G.eval_eq]
  split <;> simp

/-- Uniform in the height, modulus, determinant, prime, half-spaces, four
rational forms and five weights. The lengths hypothesis ensures that both
squares contain all the nonzero terms. -/
def FourBound (c σ : ℝ) (J : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y H : ℝ) (d p : ℕ) [NeZero d] [Fact p.Prime] (D : ℤ)
    (F : Finset Face) (G : Forms p) (g : Residue d → Residue d → ℂ),
    1 ≤ Y → 2 ≤ H → H ≤ Y^(c/16) → (d:ℝ) ≤ H → D ≠ 0 → |(D:ℝ)| ≤ H →
    Y/H ≤ p → (p:ℝ) ≤ H*Y → F.card ≤ J → (∀ f ∈ F, Face.low H f) →
    unit g → lengths Y H F g → G.axes H → gowersNorm 3 (G.f 0) ≤ Y^(-c) →
    ‖sumFour (H*Y) F G D g‖ ≤ C * Y^(2-σ)

theorem lemma_3_1_stronger (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ)
    (he : 0 < ε) : FourBound c (7*c/32-ε) J := by
  obtain ⟨C,hC,H⟩ := finite_uniform J he
  refine ⟨C,hC,?_⟩
  intro Y H₁ d p _ _ D F G g hy hh hu hd hn hD hp hp' hj hf hg hl ha hw
  have hy' := zero_lt_one.trans_le hy
  rw [weight_eq hy' c] at hw
  have h : Input Y H₁ (Y^(c/32)) F G.quad D g :=
    ⟨scales_of_power hc hc' hy hh hu,hd,hn,hD,hp,hp',hf,hg,hl.confined G D,G.heights ha,hw⟩
  rw [sumFour_eq]
  refine (H h hj).trans_eq ?_
  rw [rate_eq hy',mul_assoc,← Real.rpow_add hy']
  congr 2
  ring

/-- The published saving even without the subpower loss at fixed c. -/
theorem lemma_3_1 (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ) :
    FourBound c (c/16) J := by
  rw [show c/16 = 7*c/32-5*c/32 by ring]
  exact lemma_3_1_stronger hc hc' J (by positivity)

end Columns

end Plane

end
end
end Complements
end
