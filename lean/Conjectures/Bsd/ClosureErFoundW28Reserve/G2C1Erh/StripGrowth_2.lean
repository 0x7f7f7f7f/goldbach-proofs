import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.StripGrowth_1

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real

namespace G2C1Beal55Split

section EulerBounds
variable (K : Type) [Field K] [NumberField K]

/-- Lower bound `(1/2) ^ finrank ℚ K ≤ ‖dedekindZeta K s‖` for `2 ≤ s.re`. -/
theorem norm_dedekindZeta_ge_half_pow {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤ ‖dedekindZeta K s‖ := by
  have hs1 : 1 < s.re := by linarith
  have heuler := Artin.Dedekind.euler K hs1
  have hnorm_t := (continuous_norm.tendsto _).comp heuler
  refine ge_of_tendsto' hnorm_t fun S => ?_
  dsimp only [Function.comp_apply]
  rw [norm_prod]
  let P : Finset Nat.Primes := S.image FinPlace.resPrime
  have hsub : S ⊆ P.biUnion (fun p => pPlaces K p.val) := by
    intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨v.resPrime, Finset.mem_image_of_mem _ hv, mem_pPlaces.mpr rfl⟩
  have hterm : ∀ v : FinPlace K,
      1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ) ≤
        ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ := by
    intro v
    have hp2 : (2 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    have hf1 : 1 ≤ v.f := FinPlace.f_pos v
    have habs_ge : (v.resPrime.val : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast Nat.le_self_pow (by omega) v.resPrime.val
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    have hw_norm : ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by
      simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
      calc
        (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (v.resPrime.val : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) habs_ge (by norm_num)
    have hlt1 : (v.resPrime.val : ℝ) ^ (-2 : ℝ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    have hden_pos : 0 < ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
      rw [norm_one] at htri
      linarith
    have htri : ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by
      calc
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ ‖(1 : ℂ)‖ + ‖Artin.Dedekind.weight K s v.asIdeal‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ) := by rw [norm_one]; linarith
    have hprod_le : (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) *
        ‖1 - Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 := by
      calc
        (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) * ‖1 - Artin.Dedekind.weight K s v.asIdeal‖
          ≤ (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) * (1 + (v.resPrime.val : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left htri (by linarith)
        _ ≤ 1 := by nlinarith [sq_nonneg ((v.resPrime.val : ℝ) ^ (-2 : ℝ))]
    rw [norm_inv, ← one_div, le_div_iff₀ hden_pos]
    exact hprod_le
  have hmem01 : ∀ p : Nat.Primes, 0 < 1 - (p.val : ℝ) ^ (-2 : ℝ) ∧ 1 - (p.val : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    intro p
    have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hlt1 : (p.val : ℝ) ^ (-2 : ℝ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    exact ⟨by linarith, by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-2 : ℝ)]⟩
  have hdisj : Set.PairwiseDisjoint (P : Set Nat.Primes) (fun p => pPlaces K p.val) := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hne (Subtype.ext ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2)))
  have hprod_ge : (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤
      ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := by
    have hpow_eq : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ))) ^ Module.finrank ℚ K =
        ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := (Finset.prod_pow _ _ _).symm
    rw [← hpow_eq, one_div]
    have hpos_prod : 0 < ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) :=
      Finset.prod_pos fun p _ => (hmem01 p).1
    have hinv_eq : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)))⁻¹ =
        ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ))⁻¹ := by rw [Finset.prod_inv_distrib]
    have hle2 : (∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)))⁻¹ ≤ 2 := by
      rw [hinv_eq]
      exact (prod_prime_euler_le (by norm_num : (1 : ℝ) < 2) P).trans tsum_rpow_neg_two_le
    have hge_half : (2 : ℝ)⁻¹ ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) := by
      rw [inv_le_comm₀ (by norm_num) hpos_prod]
      exact hle2
    exact pow_le_pow_left₀ (by positivity) hge_half _
  calc
    (1 / 2 : ℝ) ^ Module.finrank ℚ K
      ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ Module.finrank ℚ K := hprod_ge
    _ ≤ ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-2 : ℝ)) ^ (pPlaces K p.val).card := by
        refine prod_le_prod_nonneg (fun p _ => pow_nonneg (hmem01 p).1.le _) fun p _ => ?_
        have _ : Fact p.val.Prime := ⟨p.prop⟩
        exact pow_le_pow_of_le_one (hmem01 p).1.le (hmem01 p).2 (card_pPlaces_le K p.val)
    _ = ∏ p ∈ P, ∏ v ∈ pPlaces K p.val, (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Finset.prod_congr rfl (fun v hv => by rw [mem_pPlaces.mp hv]), Finset.prod_const]
    _ = ∏ v ∈ P.biUnion (fun p => pPlaces K p.val), (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) :=
        (Finset.prod_biUnion hdisj).symm
    _ ≤ ∏ v ∈ S, (1 - (v.resPrime.val : ℝ) ^ (-2 : ℝ)) := by
        rw [← Finset.prod_sdiff hsub]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun v _ => (hmem01 v.resPrime).1.le)
          (prod_le_one_real (fun v _ => (hmem01 v.resPrime).1.le) fun v _ => (hmem01 v.resPrime).2)
    _ ≤ ∏ v ∈ S, ‖(1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹‖ :=
        prod_le_prod_nonneg (fun v _ => (hmem01 v.resPrime).1.le) (fun v _ => hterm v)

end EulerBounds

section BoundaryAndCrudeStrip

variable (K : Type) [Field K] [NumberField K]

/-- On the line `Re(z) = -1/2`, `(1 : Hecke K).invArch z ≠ 0`. -/
lemma invArch_ne_zero_neg_half (t : ℝ) :
    (1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) ≠ 0 := by
  unfold Hecke.invArch
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  by_cases hw : w.IsReal
  · simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m hm => ?_)
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
  · simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Complex.Gamma_ne_zero fun m hm => ?_))
    · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    · have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith

/-- Boundary bound on `Re(z) = 3/2` for `g z / (z + 2)^(n + 1)`. -/
lemma norm_scaled_three_halves {g : ℂ → ℂ} (hg : IsContinuation K g) (z : ℂ) (hz : z.re = 3 / 2) :
    ‖g z / (z + 2) ^ (Module.finrank ℚ K + 1)‖ ≤
      (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
  have hz1 : 1 < z.re := by linarith
  rw [hg.eqOn z hz1, norm_div, norm_mul, norm_pow]
  have hzeta := norm_dedekindZeta_le_three_pow K (by linarith : 3 / 2 ≤ z.re)
  have hz2_ge : 1 ≤ ‖z + 2‖ := by
    have hre : (z + 2).re = 7 / 2 := by simp [hz]; norm_num
    have := Complex.re_le_norm (z + 2)
    linarith
  have hz1_le : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]
    nlinarith
  have hd_ge : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast this
  have hpow_ge : 1 ≤ ‖z + 2‖ ^ Module.finrank ℚ K := one_le_pow₀ hz2_ge
  have hdiv_le : ‖z - 1‖ * ‖dedekindZeta K z‖ / ‖z + 2‖ ^ (Module.finrank ℚ K + 1) ≤
      ‖dedekindZeta K z‖ := by
    rw [pow_succ', div_le_iff₀ (by positivity)]
    calc
      ‖z - 1‖ * ‖dedekindZeta K z‖ ≤ ‖z + 2‖ * ‖dedekindZeta K z‖ :=
        mul_le_mul_of_nonneg_right hz1_le (norm_nonneg _)
      _ ≤ ‖dedekindZeta K z‖ * (‖z + 2‖ * ‖z + 2‖ ^ Module.finrank ℚ K) := by
        rw [mul_comm (‖z + 2‖), ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hpow_ge
  calc
    ‖z - 1‖ * ‖dedekindZeta K z‖ / ‖z + 2‖ ^ (Module.finrank ℚ K + 1)
      ≤ ‖dedekindZeta K z‖ := hdiv_le
    _ ≤ (3 : ℝ) ^ Module.finrank ℚ K := hzeta
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K := by gcongr; norm_num
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| :=
        le_mul_of_one_le_right (by positivity) hd_ge

/-- Boundary bound on `Re(z) = -1/2` for `g z / (z + 2)^(n + 1)`. -/
lemma norm_scaled_neg_half {g : ℂ → ℂ} (hg : IsContinuation K g) (z : ℂ) (hz : z.re = -1 / 2) :
    ‖g z / (z + 2) ^ (Module.finrank ℚ K + 1)‖ ≤
      (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let t : ℝ := z.im
  have hz_eq : z = (⟨-1 / 2, t⟩ : ℂ) := Complex.ext hz rfl
  rw [hz_eq]
  let w : ℂ := ⟨3 / 2, -t⟩
  have hne1 : (⟨-1 / 2, t⟩ : ℂ) ≠ 1 := by
    intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
  have hgz : g (⟨-1 / 2, t⟩ : ℂ) = ((⟨-1 / 2, t⟩ : ℂ) - 1) * (1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ) := by
    have hL := congrFun hg.meromorphicZeta_eq_L (⟨-1 / 2, t⟩ : ℂ)
    rw [← hL, meromorphicZeta, mul_div_cancel₀ _ (sub_ne_zero.mpr hne1)]
  have hLz : (1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ) =
      (1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) * Thesis.Z (1 : Hecke K).standard 1 (⟨-1 / 2, t⟩ : ℂ) :=
    (1 : Hecke K).L_eq_arch_mul_Z (invArch_ne_zero_neg_half K t)
  have hinvW : (1 : Hecke K).invArch w ≠ 0 :=
    (1 : Hecke K).invArch_ne (by simp [w])
  have hLw : dedekindZeta K w =
      (1 : Hecke K).invArch w * Thesis.Z (1 : Hecke K).standard 1 w := by
    rw [← trivialL_eq_dedekindZeta K (by simp [w]; norm_num : (1 : ℝ) < w.re)]
    exact (1 : Hecke K).L_eq_arch_mul_Z hinvW
  have hnorm_L : ‖(1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ)‖ ≤
      (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (1 + |t|) ^ Module.finrank ℚ K := by
    rw [hLz, norm_mul, norm_Z_standard_neg_half K t]
    have hZeq : ‖Thesis.Z (1 : Hecke K).standard 1 w‖ =
        ‖dedekindZeta K w‖ / ‖(1 : Hecke K).invArch w‖ := by
      rw [hLw, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hinvW)]
    rw [hZeq]
    have hrearr : ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ)‖ *
        (|(NumberField.discr K : ℝ)| * (‖dedekindZeta K w‖ / ‖(1 : Hecke K).invArch w‖)) =
        ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch w‖ *
          |(NumberField.discr K : ℝ)| * ‖dedekindZeta K w‖ := by
      rw [norm_div]; ring
    rw [hrearr]
    have h1 := norm_invArch_ratio_neg_half K t
    have h2 := norm_dedekindZeta_le_three_pow K (by simp [w] : (3 / 2 : ℝ) ≤ w.re)
    calc
      ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch w‖ *
          |(NumberField.discr K : ℝ)| * ‖dedekindZeta K w‖
        ≤ (1 + |t|) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
            (3 : ℝ) ^ Module.finrank ℚ K := by
          gcongr
      _ = (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
            (1 + |t|) ^ Module.finrank ℚ K := by ring
  have hnorm_eq : ‖(⟨-1 / 2, t⟩ : ℂ) - 1‖ = ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hz2_pos : 0 < ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    have h := Complex.re_le_norm ((⟨-1 / 2, t⟩ : ℂ) + 2)
    simp at h; linarith
  have h1t_le : 1 + |t| ≤ 2 * ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  rw [hgz, norm_div, norm_mul, hnorm_eq, norm_pow, pow_succ',
    mul_div_mul_left _ _ hz2_pos.ne']
  calc
    ‖(1 : Hecke K).L ∅ (⟨-1 / 2, t⟩ : ℂ)‖ / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ ^ Module.finrank ℚ K
      ≤ (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          (1 + |t|) ^ Module.finrank ℚ K / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖ ^ Module.finrank ℚ K := by
        gcongr
    _ = (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          ((1 + |t|) / ‖(⟨-1 / 2, t⟩ : ℂ) + 2‖) ^ Module.finrank ℚ K := by
        rw [div_pow]; ring
    _ ≤ (3 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
          (2 : ℝ) ^ Module.finrank ℚ K := by
        gcongr
        exact (div_le_iff₀ hz2_pos).mpr h1t_le
    _ = (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| := by
        rw [mul_right_comm, ← mul_pow]
        norm_num

/-- Uniform bound on `‖Complex.Gamma w‖` on any compact vertical strip `0 < a ≤ w.re ≤ b`. -/
lemma norm_Gamma_le_on_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {w : ℂ}
    (h1 : a ≤ w.re) (h2 : w.re ≤ b) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma a + Real.Gamma b := by
  have hw0 : 0 < w.re := lt_of_lt_of_le ha h1
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  have hint_a : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hint_b : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (b - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (lt_of_lt_of_le ha hab)
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖ ≤
        Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total x 1 with hle1 | hge1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hx0 hle1 (by linarith))
        (Real.rpow_nonneg hx0.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx0.le _)
        (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
  calc
    ‖∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1)) := by
        refine setIntegral_mono_on ?_ (hint_a.add hint_b) measurableSet_Ioi hdom
        have hint_w : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (w.re - 1)) (Ioi 0) :=
          Real.GammaIntegral_convergent hw0
        refine hint_w.congr_fun (fun x hx => ?_) measurableSet_Ioi
        have hx0 : 0 < x := hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    _ = (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (a - 1)) +
          (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1)) :=
        integral_add hint_a hint_b
    _ = Real.Gamma a + Real.Gamma b := by
        rw [Real.Gamma_eq_integral ha, Real.Gamma_eq_integral (lt_of_lt_of_le ha hab)]

/-- Elementary bound `‖Complex.sin z‖ ≤ Real.exp |z.im|`. -/
lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc
    ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact le_abs_self _
        · exact neg_le_abs _
    _ = Real.exp |z.im| := by ring

end BoundaryAndCrudeStrip

end G2C1Beal55Split
