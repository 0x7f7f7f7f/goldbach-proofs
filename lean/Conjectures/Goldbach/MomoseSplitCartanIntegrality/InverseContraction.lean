import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LogPairing

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.InverseContraction in the Goldbach archive (Apache-2.0).

section InverseContractStep

/-! A correction in the affine algebra and a regular correction halve the error. -/

noncomputable section

open DiskLog
open scoped LaurentSeries PowerSeries

namespace InverseContract

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {ρ ε d C K : ℝ}
variable {S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩} {T : ι → ℂ_[p]⸨X⸩} {P Q : ℂ_[p]⸨X⸩}

theorem ContractionData.mono (sys : ContractionData ρ C S T) (h : C ≤ K) : ContractionData ρ K S T := by
  refine ⟨sys.bounded, sys.affine, sys.regular, ?_⟩
  intro E d e hd he ht
  obtain ⟨H, hH, U, hh, hu, hr⟩ := sys.split E d e hd he ht
  have hcd := mul_le_mul_of_nonneg_right h hd.nonneg
  exact ⟨H, hH, U, hh.mono hcd, hu.mono hcd, hr.mono (mul_le_mul_of_nonneg_right h he)⟩

/-- One approximation. The radius ε for the two factors stays fixed while d decreases. -/
structure Stage (ρ ε d : ℝ) (S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩) (P Q : ℂ_[p]⸨X⸩) where
  F : ℂ_[p]⸨X⸩
  R : ℂ_[p]⟦X⟧
  affine : F ∈ S
  nearF : Bound ρ (F - 1) ε
  nearR : Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) ε
  residual : Bound ρ (P * (R : ℂ_[p]⸨X⸩) - Q * F) d

def initial (S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩) (hP : Bound ρ (P - 1) d)
    (hQ : Bound ρ (Q - 1) d) (h : d ≤ ε) : Stage ρ ε d S P Q where
  F := 1
  R := 1
  affine := S.one_mem
  nearF := by rw [sub_self]; exact (Bound.zero hP.pos).mono (hP.nonneg.trans h)
  nearR := by
    rw [PowerSeries.coe_one, sub_self]
    exact (Bound.zero hP.pos).mono (hP.nonneg.trans h)
  residual := by
    rw [PowerSeries.coe_one, mul_one, mul_one]
    have hsub := hP.sub_same hQ
    rwa [sub_sub_sub_cancel_right] at hsub

private theorem residual_identity (P Q F H R U : ℂ_[p]⸨X⸩) :
    P * (R - U) - Q * (F + H) =
      (P * R - Q * F - H - U) - (P - 1) * U - (Q - 1) * H := by
  rw [mul_sub, mul_add, sub_mul, sub_mul, one_mul, one_mul]
  abel

private theorem residual_bound (hP : Bound ρ (P - 1) ε) (hQ : Bound ρ (Q - 1) ε)
    (hc : 0 ≤ C) (hsmall : 2 * C * ε ≤ 1 / 2) (hd : 0 ≤ d)
    {F H R U : ℂ_[p]⸨X⸩} (hh : Bound ρ H (C * d)) (hu : Bound ρ U (C * d))
    (hg : Bound ρ (P * R - Q * F - H - U) (C * (2 * ε * d))) :
    Bound ρ (P * (R - U) - Q * (F + H)) (d * (1 / 2)) := by
  have h₁ : C * (2 * ε * d) ≤ d * (1 / 2) := by
    calc
      _ = d * (2 * C * ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hd
  have h₂ : ε * (C * d) ≤ d * (1 / 2) := by
    refine le_trans ?_ h₁
    have hn := mul_nonneg (mul_nonneg hc hP.nonneg) hd
    linarith
  rw [residual_identity]
  exact ((hg.mono h₁).sub_same ((hP.mul hu).mono h₂)).sub_same ((hQ.mul hh).mono h₂)

/-- The signs are F' = F + H and R' = R - U for the residual P R - Q F. -/
theorem ContractionData.step (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) ε) (hQ : Bound ρ (Q - 1) ε)
    (hc : 0 ≤ C) (hε : ε ≤ 1 / 2) (hsmall : 2 * C * ε ≤ 1 / 2)
    (hstep : C * d ≤ ε) (s : Stage ρ ε d S P Q) :
    ∃ t : Stage ρ ε (d * (1 / 2)) S P Q, Bound ρ (t.F - s.F) (C * d) ∧
      Bound ρ ((t.R : ℂ_[p]⸨X⸩) - (s.R : ℂ_[p]⸨X⸩)) (C * d) := by
  have ht := sys.test_residual hlog hε hP hQ s.affine s.nearF s.nearR s.residual
  have he := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hP.nonneg) s.residual.nonneg
  obtain ⟨H, hH, U, hh, hu, hg⟩ := sys.split _ d (2 * ε * d) s.residual he ht
  have hf : Bound ρ (s.F + H - 1) ε := by
    rw [add_sub_right_comm]
    exact s.nearF.add_same (hh.mono hstep)
  have hr : Bound ρ (((s.R - U : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) - 1) ε := by
    rw [PowerSeries.coe_sub, sub_right_comm]
    exact s.nearR.sub_same (hu.mono hstep)
  have hnew : Bound ρ (P * ((s.R - U : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) - Q * (s.F + H))
      (d * (1 / 2)) := by
    rw [PowerSeries.coe_sub]
    exact residual_bound hP hQ hc hsmall s.residual.nonneg hh hu hg
  refine ⟨⟨s.F + H, s.R - U, S.add_mem s.affine hH, hf, hr, hnew⟩, ?_, ?_⟩
  · change Bound ρ (s.F + H - s.F) (C * d)
    rwa [add_sub_cancel_left]
  · change Bound ρ (((s.R - U : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) - (s.R : ℂ_[p]⸨X⸩)) (C * d)
    rw [PowerSeries.coe_sub, sub_right_comm, sub_self, zero_sub]
    exact hu.neg

end InverseContract

end
end InverseContractStep

section InverseContractSequence

/-! Simultaneous geometric approximations in the affine algebra and the regular ring. -/

noncomputable section

open DiskLog
open scoped LaurentSeries PowerSeries

namespace InverseContract

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {ρ C δ : ℝ}
variable {S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩} {T : ι → ℂ_[p]⸨X⸩} {P Q : ℂ_[p]⸨X⸩}

def radius (C : ℝ) : ℝ := 1 / (4 * (max 1 C) ^ 2)

theorem radius_pos (C : ℝ) : 0 < radius C := by
  have hk : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  unfold radius
  positivity

theorem small_constants (hc : 1 ≤ C) (hδ : 0 ≤ δ)
    (hs : δ ≤ 1 / (4 * C ^ 2)) :
    δ ≤ C * δ ∧ C * δ ≤ 1 / 2 ∧ 2 * C * (C * δ) ≤ 1 / 2 := by
  have hc0 := zero_lt_one.trans_le hc
  have ht := (le_div_iff₀ (by positivity : 0 < 4 * C ^ 2)).mp hs
  have h₂ : 2 * C * (C * δ) ≤ 1 / 2 := by linarith
  have h₁ : C * δ ≤ 1 / 2 :=
    (le_mul_of_one_le_left (mul_nonneg hc0.le hδ) (by linarith : 1 ≤ 2 * C)).trans h₂
  exact ⟨le_mul_of_one_le_left hδ hc, h₁, h₂⟩

/-- Simultaneous approximations with uniform bounds and geometric increments. -/
structure Approximates (ρ A δ : ℝ) (S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩)
    (P Q : ℂ_[p]⸨X⸩) (F : ℕ → ℂ_[p]⸨X⸩) (R : ℕ → ℂ_[p]⟦X⟧) : Prop where
  initialF : F 0 = 1
  initialR : R 0 = 1
  affine : ∀ n, F n ∈ S
  nearF : ∀ n, Bound ρ (F n - 1) A
  nearR : ∀ n, Bound ρ ((R n : ℂ_[p]⸨X⸩) - 1) A
  residual : ∀ n : ℕ, Bound ρ (P * (R n : ℂ_[p]⸨X⸩) - Q * F n) (δ * (1 / 2) ^ n)
  stepF : ∀ n : ℕ, Bound ρ (F (n + 1) - F n) (A * (1 / 2) ^ n)
  stepR : ∀ n : ℕ, Bound ρ ((R (n + 1) : ℂ_[p]⸨X⸩) - (R n : ℂ_[p]⸨X⸩)) (A * (1 / 2) ^ n)

theorem ContractionData.sequence_of_one_le (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) δ) (hQ : Bound ρ (Q - 1) δ)
    (hc : 1 ≤ C) (hs : δ ≤ 1 / (4 * C ^ 2)) :
    ∃ F R, Approximates ρ (C * δ) δ S P Q F R := by
  obtain ⟨hle, hε, hsmall⟩ := small_constants hc hP.nonneg hs
  have hc0 := zero_le_one.trans hc
  let W := fun n : ℕ => Stage ρ (C * δ) (δ * (1 / 2) ^ n) S P Q
  let start : W 0 := by
    have hzero : δ * (1 / 2 : ℝ) ^ (0 : ℕ) = δ := by rw [pow_zero, mul_one]
    exact initial S (hP.mono hzero.ge) (hQ.mono hzero.ge) (hzero.le.trans hle)
  have advance (n : ℕ) (s : W n) : ∃ t : W (n + 1),
      Bound ρ (t.F - s.F) (C * δ * (1 / 2) ^ n) ∧
      Bound ρ ((t.R : ℂ_[p]⸨X⸩) - (s.R : ℂ_[p]⸨X⸩)) (C * δ * (1 / 2) ^ n) := by
    have hstep : C * (δ * (1 / 2 : ℝ) ^ n) ≤ C * δ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hc0 hP.nonneg)
        (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨t, hf, hr⟩ := sys.step hlog (hP.mono hle) (hQ.mono hle) hc0 hε hsmall hstep s
    have hd : Bound ρ (P * (t.R : ℂ_[p]⸨X⸩) - Q * t.F) (δ * (1 / 2) ^ (n + 1)) := by
      rw [pow_succ, ← mul_assoc]
      exact t.residual
    rw [← mul_assoc] at hf hr
    exact ⟨⟨t.F, t.R, t.affine, t.nearF, t.nearR, hd⟩, hf, hr⟩
  let seq : ∀ n, W n := Nat.rec (motive := W) start (fun n s => (advance n s).choose)
  have moves (n : ℕ) :
      Bound ρ ((seq (n + 1)).F - (seq n).F) (C * δ * (1 / 2) ^ n) ∧
      Bound ρ (((seq (n + 1)).R : ℂ_[p]⸨X⸩) - ((seq n).R : ℂ_[p]⸨X⸩))
        (C * δ * (1 / 2) ^ n) :=
    (advance n (seq n)).choose_spec
  exact ⟨fun n => (seq n).F, fun n => (seq n).R, rfl, rfl, fun n => (seq n).affine,
    fun n => (seq n).nearF, fun n => (seq n).nearR, fun n => (seq n).residual,
    fun n => (moves n).1, fun n => (moves n).2⟩

theorem ContractionData.sequence (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) δ) (hQ : Bound ρ (Q - 1) δ) (hs : δ ≤ radius C) :
    ∃ F R, Approximates ρ (max 1 C * δ) δ S P Q F R :=
  (sys.mono (le_max_right 1 C)).sequence_of_one_le hlog hP hQ (le_max_left _ _) hs

theorem ContractionData.approximate (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) δ) (hQ : Bound ρ (Q - 1) δ) (hs : δ ≤ radius C) (n : ℕ) :
    ∃ F ∈ S, ∃ R : ℂ_[p]⟦X⟧, Bound ρ (F - 1) (1 / 2) ∧
      Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2) ∧
      Bound ρ (P * (R : ℂ_[p]⸨X⸩) - Q * F) ((1 / 2) ^ n) := by
  obtain ⟨F, R, h⟩ := sys.sequence hlog hP hQ hs
  obtain ⟨hle, hε, _⟩ := small_constants (le_max_left 1 C) hP.nonneg hs
  have hδ : δ ≤ 1 := (hle.trans hε).trans (by norm_num)
  exact ⟨F n, h.affine n, R n, (h.nearF n).mono hε, (h.nearR n).mono hε,
    (h.residual n).mono (mul_le_of_le_one_left (by positivity) hδ)⟩

end InverseContract

end
end InverseContractSequence

section InverseContractLimit

/-! Uniform tail control and coefficient limits. Only the coefficient field is completed. -/

noncomputable section

open Filter Topology DiskLog
open scoped LaurentSeries PowerSeries

namespace InverseContract

section Tail

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ρ A : ℝ}
variable {x : ℕ → K⸨X⸩}

theorem tail_bound (hs : ∀ n : ℕ, Bound ρ (x (n + 1) - x n) (A * (1 / 2) ^ n))
    {n m : ℕ} (hnm : n ≤ m) : Bound ρ (x m - x n) (A * (1 / 2) ^ n) := by
  have hA : 0 ≤ A := by simpa only [pow_zero, mul_one] using (hs 0).nonneg
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact (Bound.zero (hs n).pos).mono (hs n).nonneg
  | succ m hnm ih =>
    have hle := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hnm) hA
    have ht := ((hs m).mono hle).add_same ih
    rwa [sub_add_sub_cancel] at ht

theorem cauchy_coeff (hs : ∀ n : ℕ, Bound ρ (x (n + 1) - x n) (A * (1 / 2) ^ n))
    (j : ℤ) : CauchySeq (fun n => (x n).coeff j) := by
  refine SeminormedAddCommGroup.cauchySeq_of_le_geometric
    (C := A / ρ ^ j) (by norm_num : (1 / 2 : ℝ) < 1) ?_
  intro n
  rw [norm_sub_rev, ← HahnSeries.coeff_sub, div_mul_eq_mul_div]
  exact (hs n).coeff_le j

variable [CompleteSpace K]

theorem coefficient_limit (hs : ∀ n : ℕ, Bound ρ (x (n + 1) - x n) (A * (1 / 2) ^ n)) :
    ∃ b : ℤ → K, (∀ j, Tendsto (fun n => (x n).coeff j) atTop (𝓝 (b j))) ∧
      ∀ n : ℕ, ∀ j : ℤ, ‖b j - (x n).coeff j‖ * ρ ^ j ≤ A * (1 / 2) ^ n := by
  choose b hb using fun j => cauchySeq_tendsto_of_complete (cauchy_coeff hs j)
  refine ⟨b, hb, fun n j => ?_⟩
  refine le_of_tendsto (((hb j).sub_const ((x n).coeff j)).norm.mul_const (ρ ^ j)) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  simpa only [HahnSeries.coeff_sub] using (tail_bound hs hm).le j

theorem regular_limit {R : ℕ → K⟦X⟧}
    (hs : ∀ n : ℕ, Bound ρ ((R (n + 1) : K⸨X⸩) - (R n : K⸨X⸩)) (A * (1 / 2) ^ n)) :
    ∃ U : K⟦X⟧, ∀ n : ℕ, Bound ρ ((U : K⸨X⸩) - (R n : K⸨X⸩)) (A * (1 / 2) ^ n) := by
  obtain ⟨b, _, hb⟩ := coefficient_limit (x := fun n => (R n : K⸨X⸩)) hs
  refine ⟨PowerSeries.mk fun i => b (i : ℤ), fun n => ?_⟩
  rw [← PowerSeries.coe_sub]
  refine Bound.of_powerSeries (hs 0).pos fun i => ?_
  rw [map_sub, PowerSeries.coeff_mk]
  simpa only [LaurentSeries.coeff_coe_powerSeries, zpow_natCast] using hb n (i : ℤ)

theorem tendsto_coeff_of_geometric {y : K⸨X⸩}
    (h : ∀ n : ℕ, Bound ρ (y - x n) (A * (1 / 2) ^ n)) (j : ℤ) :
    Tendsto (fun n => (x n).coeff j) atTop (𝓝 (y.coeff j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => A * (1 / 2) ^ n / ρ ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A).div_const (ρ ^ j)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev, ← HahnSeries.coeff_sub]
  exact (h n).coeff_le j

end Tail

variable {p : ℕ} [Fact p.Prime] {ρ A δ : ℝ}
variable {S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩} {P Q : ℂ_[p]⸨X⸩}
variable {F : ℕ → ℂ_[p]⸨X⸩} {R : ℕ → ℂ_[p]⟦X⟧}

theorem Approximates.tailF (h : Approximates ρ A δ S P Q F R) {n m : ℕ} (hnm : n ≤ m) :
    Bound ρ (F m - F n) (A * (1 / 2) ^ n) :=
  tail_bound h.stepF hnm

theorem Approximates.tailR (h : Approximates ρ A δ S P Q F R) {n m : ℕ} (hnm : n ≤ m) :
    Bound ρ ((R m : ℂ_[p]⸨X⸩) - (R n : ℂ_[p]⸨X⸩)) (A * (1 / 2) ^ n) :=
  tail_bound (x := fun i => (R i : ℂ_[p]⸨X⸩)) h.stepR hnm

theorem Approximates.limitF (h : Approximates ρ A δ S P Q F R) :
    ∃ b : ℤ → ℂ_[p], (∀ j, Tendsto (fun n => (F n).coeff j) atTop (𝓝 (b j))) ∧
      ∀ n : ℕ, ∀ j : ℤ, ‖b j - (F n).coeff j‖ * ρ ^ j ≤ A * (1 / 2) ^ n :=
  coefficient_limit h.stepF

/-- The regular limit is a single power series U. The products Q * F n tend to
the genuine Laurent series P * U in the weighted coefficient bound. -/
theorem Approximates.limitR (h : Approximates ρ A δ S P Q F R)
    (hP : Bound ρ (P - 1) δ) (hδ : δ ≤ A) (hA : A ≤ 1) :
    ∃ U : ℂ_[p]⟦X⟧, Bound ρ ((U : ℂ_[p]⸨X⸩) - 1) A ∧
      (∀ n : ℕ, Bound ρ ((U : ℂ_[p]⸨X⸩) - (R n : ℂ_[p]⸨X⸩)) (A * (1 / 2) ^ n)) ∧
      ∀ n : ℕ, Bound ρ (P * (U : ℂ_[p]⸨X⸩) - Q * F n) (A * (1 / 2) ^ n) := by
  obtain ⟨U, hu⟩ := regular_limit (R := R) h.stepR
  have hp : Bound ρ P 1 := by
    have ht := (hP.mono (hδ.trans hA)).add_same (Bound.one hP.pos)
    rwa [sub_add_cancel] at ht
  refine ⟨U, ?_, hu, fun n => ?_⟩
  · simpa only [h.initialR, PowerSeries.coe_one, pow_zero, mul_one] using hu 0
  · have ht := hp.mul (hu n)
    rw [mul_sub, one_mul] at ht
    have he := (h.residual n).mono (mul_le_mul_of_nonneg_right hδ (by positivity))
    have hv := ht.add_same he
    rwa [sub_add_sub_cancel] at hv

end InverseContract

end
end InverseContractLimit

section InverseContract

/-! The local inverse in approximation form. The regular multiplier can be fixed
for every precision, and each affine approximant belongs to the original subalgebra. -/

noncomputable section

open Filter Topology DiskLog
open scoped LaurentSeries PowerSeries

namespace InverseContract

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {ρ C δ : ℝ}
variable {S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩} {T : ι → ℂ_[p]⸨X⸩} {P Q : ℂ_[p]⸨X⸩}

/-- For K = max 1 C, input radius δ ≤ 1/(4K²) suffices. The approximation
and the entire tail of the affine sequence have error at most K δ / 2^n. -/
theorem ContractionData.limit (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) δ) (hQ : Bound ρ (Q - 1) δ) (hs : δ ≤ radius C) :
    ∃ (F : ℕ → ℂ_[p]⸨X⸩) (R : ℂ_[p]⟦X⟧), F 0 = 1 ∧
      (∀ n, F n ∈ S) ∧ (∀ n, Bound ρ (F n - 1) (1 / 2)) ∧
      Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2) ∧
      (∀ n m : ℕ, n ≤ m → Bound ρ (F m - F n) (max 1 C * δ * (1 / 2) ^ n)) ∧
      (∀ n : ℕ, Bound ρ (P * (R : ℂ_[p]⸨X⸩) - Q * F n) (max 1 C * δ * (1 / 2) ^ n)) ∧
      (∀ j : ℤ, Tendsto (fun n => (Q * F n).coeff j) atTop
        (𝓝 ((P * (R : ℂ_[p]⸨X⸩)).coeff j))) ∧
      ∃ b : ℤ → ℂ_[p], (∀ j, Tendsto (fun n => (F n).coeff j) atTop (𝓝 (b j))) ∧
        ∀ n : ℕ, ∀ j : ℤ, ‖b j - (F n).coeff j‖ * ρ ^ j ≤ max 1 C * δ * (1 / 2) ^ n := by
  obtain ⟨F, R, h⟩ := sys.sequence hlog hP hQ hs
  obtain ⟨hle, hε, _⟩ := small_constants (le_max_left 1 C) hP.nonneg hs
  obtain ⟨U, hu, _, hlim⟩ := h.limitR hP hle (hε.trans (by norm_num))
  exact ⟨F, U, h.initialF, h.affine, fun n => (h.nearF n).mono hε, hu.mono hε,
    fun _ _ hnm => h.tailF hnm, hlim,
    tendsto_coeff_of_geometric (x := fun n => Q * F n) hlim, h.limitF⟩

/-- A fixed regular factor for all precision levels. -/
theorem ContractionData.fixed_regular (sys : ContractionData ρ C S T) (hlog : SameLogs ρ T P Q)
    (hP : Bound ρ (P - 1) δ) (hQ : Bound ρ (Q - 1) δ) (hs : δ ≤ radius C) :
    ∃ R : ℂ_[p]⟦X⟧, Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2) ∧
      ∀ n : ℕ, ∃ F ∈ S, Bound ρ (F - 1) (1 / 2) ∧
        Bound ρ (P * (R : ℂ_[p]⸨X⸩) - Q * F) ((1 / 2) ^ n) := by
  obtain ⟨F, R, _, hf, hF, hR, _, hb, _⟩ := sys.limit hlog hP hQ hs
  have hε := (small_constants (le_max_left 1 C) hP.nonneg hs).2.1
  refine ⟨R, hR, fun n => ⟨F n, hf n, hF n, (hb n).mono ?_⟩⟩
  exact mul_le_of_le_one_left (by positivity) (hε.trans (by norm_num))

end InverseContract

end
end InverseContract
