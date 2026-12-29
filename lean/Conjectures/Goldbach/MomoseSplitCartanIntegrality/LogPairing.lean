import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LogPairing in the Goldbach archive (Apache-2.0).

section InverseContractBound

/-! Difference estimates for the normalized logarithm on a Laurent Gauss ball. -/

noncomputable section

open scoped LaurentSeries PowerSeries

namespace DiskLog.Bound

variable {K : Type*} [NormedField K] {ρ A B d ε : ℝ} {x y : K⸨X⸩}

theorem zero (hρ : 0 < ρ) : Bound ρ (0 : K⸨X⸩) 0 :=
  ⟨hρ, fun j => by rw [HahnSeries.coeff_zero, norm_zero, zero_mul]⟩

theorem neg (hx : Bound ρ x A) : Bound ρ (-x) A :=
  ⟨hx.pos, fun j => by rw [HahnSeries.coeff_neg, norm_neg]; exact hx.le j⟩

variable [IsUltrametricDist K]

theorem sub (hx : Bound ρ x A) (hy : Bound ρ y B) : Bound ρ (x - y) (max A B) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem add_same (hx : Bound ρ x A) (hy : Bound ρ y A) : Bound ρ (x + y) A :=
  (hx.add hy).mono (max_le le_rfl le_rfl)

theorem sub_same (hx : Bound ρ x A) (hy : Bound ρ y A) : Bound ρ (x - y) A :=
  (hx.sub hy).mono (max_le le_rfl le_rfl)

theorem mul_sub_one (hx : Bound ρ (x - 1) ε) (hy : Bound ρ (y - 1) ε) (hε : ε ≤ 1) :
    Bound ρ (x * y - 1) ε := by
  have h : Bound ρ x 1 := by
    have h' := (hx.mono hε).add_same (Bound.one hx.pos)
    rwa [sub_add_cancel] at h'
  have ht := (h.mul hy).add_same (hx.mono (le_of_eq (one_mul ε).symm))
  rw [mul_sub, mul_one, sub_add_sub_cancel, one_mul] at ht
  exact ht

theorem pow_sub (hx : Bound ρ x ε) (hy : Bound ρ y ε) (hd : Bound ρ (x - y) d)
    (i : ℕ) : Bound ρ (x ^ (i + 1) - y ^ (i + 1)) (ε ^ i * d) := by
  induction i with
  | zero => simpa only [Nat.zero_add, pow_one, pow_zero, one_mul] using hd
  | succ i ih =>
    have h : x ^ (i + 1 + 1) - y ^ (i + 1 + 1) =
        x * (x ^ (i + 1) - y ^ (i + 1)) + y ^ (i + 1) * (x - y) := by
      rw [pow_succ' x (i + 1), pow_succ y (i + 1), mul_sub, mul_sub,
        mul_comm (y ^ (i + 1)) x, sub_add_sub_cancel]
    rw [h]
    have ht := hx.mul ih
    rw [← mul_assoc, ← pow_succ'] at ht
    exact ht.add_same ((hy.pow (i + 1)).mul hd)

end DiskLog.Bound

namespace InverseContract

open DiskLog

variable {p : ℕ} [Fact p.Prime] {ρ ε d : ℝ} {x y : ℂ_[p]⸨X⸩}

private theorem weight_decay (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (i : ℕ) :
    ((i : ℝ) + 2) * ε ^ i ≤ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, pow_succ', ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε₀ i)).trans ih
    exact (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ (i : ℝ) + 1 + 2)).trans
      (by linarith [show 0 ≤ (i : ℝ) by positivity])

private theorem higher_term (hx : Bound ρ x ε) (hy : Bound ρ y ε)
    (hd : Bound ρ (x - y) d) (hε : ε ≤ 1 / 2) (N i : ℕ) :
    Bound ρ ((((N - 1).choose (i + 1) : ℂ_[p]) / (((i + 1 : ℕ) : ℂ_[p]) + 1)) •
      (x ^ (i + 1 + 1) - y ^ (i + 1 + 1))) (2 * ε * d) := by
  refine ((hx.pow_sub hy hd (i + 1)).smul _).mono ?_
  refine (mul_le_mul_of_nonneg_right (norm_weight_le (p := p) N (i + 1))
    (mul_nonneg (pow_nonneg hx.nonneg _) hd.nonneg)).trans ?_
  have hi : ((i + 1 + 1 : ℕ) : ℝ) = (i : ℝ) + 2 := by
    push_cast
    ring
  rw [hi, pow_succ ε i, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weight_decay hx.nonneg hε i) hx.nonneg) hd.nonneg

private theorem scaled_split (x : ℂ_[p]⸨X⸩) (m : ℕ) :
    scaled ℂ_[p] (m + 1) x =
      (∑ i ∈ Finset.range m, ((((m + 1) - 1).choose (i + 1) : ℂ_[p]) /
        (((i + 1 : ℕ) : ℂ_[p]) + 1)) • (x - 1) ^ (i + 1 + 1)) + (x - 1) := by
  have h := scaled_expand_laurent (Nat.succ_ne_zero m) (x - 1)
  rw [sub_add_cancel, Finset.sum_range_succ'] at h
  simpa only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add, div_one,
    one_smul, pow_one] using h

/-- The same error bound works for all positive exponents, before taking any limit. -/
theorem scaled_sub_error (hx : Bound ρ (x - 1) ε) (hy : Bound ρ (y - 1) ε)
    (hd : Bound ρ (x - y) d) (hε : ε ≤ 1 / 2) {N : ℕ} (hN : N ≠ 0) :
    Bound ρ ((scaled ℂ_[p] N x - scaled ℂ_[p] N y) - (x - y)) (2 * ε * d) := by
  obtain _ | m := N
  · exact (hN rfl).elim
  have hd' : Bound ρ ((x - 1) - (y - 1)) d := by
    rwa [sub_sub_sub_cancel_right]
  rw [scaled_split, scaled_split, add_sub_add_comm,
    sub_sub_sub_cancel_right, add_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine Bound.sum hx.pos (mul_nonneg (mul_nonneg (by norm_num) hx.nonneg) hd.nonneg) ?_
  intro i _
  rw [← smul_sub (M := ℂ_[p]) (A := ℂ_[p]⸨X⸩)]
  exact higher_term hx hy hd' hε (m + 1) i

end InverseContract

end
end InverseContractBound

section InverseContractTest

/-! Equal tested logarithms give a small linear defect. -/

noncomputable section

open Filter Topology DiskLog
open scoped LaurentSeries PowerSeries

namespace InverseContract

variable {p : ℕ} [hp : Fact p.Prime] {ρ ε d B : ℝ}
variable {D x y : ℂ_[p]⸨X⸩} {u : ℂ_[p]}

/-- Uniform in p, including p = 2. The estimate uses only the scalar limits. -/
theorem test_sub_le (hD : Bound ρ D B) (hx : Bound ρ (x - 1) ε)
    (hy : Bound ρ (y - 1) ε) (hd : Bound ρ (x - y) d) (hε : ε ≤ 1 / 2)
    (hlogx : HasLog ρ D x u) (hlogy : HasLog ρ D y u) :
    ‖test D (x - y)‖ ≤ 2 * B * ε * d := by
  have ht := ((hlogx.limit.sub hlogy.limit).sub_const (test D (x - y))).norm
  rw [sub_self, zero_sub, norm_neg] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun r => ?_)
  have h := scaled_sub_error hx hy hd hε (pow_ne_zero r hp.out.ne_zero)
  have hc : ‖test D ((scaled ℂ_[p] (p ^ r) x - scaled ℂ_[p] (p ^ r) y) - (x - y))‖ ≤
      2 * ε * d * B := (h.mul hD).constant
  rw [map_sub, map_sub] at hc
  exact hc.trans (le_of_eq (by ring))

theorem log_zero_of_powers (hx : Bound ρ (x - 1) ε) (hε : ε ≤ 1 / 2)
    (h : ∀ m : ℕ, test D (x ^ m) = 0) : HasLog ρ D x 0 := by
  refine ⟨scaled_bounded hx (hε.trans_lt (by norm_num)), ?_⟩
  have h1 : test D 1 = 0 := by simpa only [pow_zero] using h 0
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
  change 0 = test D (scaled ℂ_[p] (p ^ r) x)
  rw [scaled_laurent, map_smul, map_sub, h, h1, sub_zero, smul_zero]

variable {ι : Type*} {S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩}
variable {T : ι → ℂ_[p]⸨X⸩} {C : ℝ}

/-- The sole approximation input. Regular corrections are honest power series. -/
def Decomposes (ρ C : ℝ) (S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩) (T : ι → ℂ_[p]⸨X⸩) : Prop :=
  ∀ (E : ℂ_[p]⸨X⸩) (d e : ℝ), Bound ρ E d → 0 ≤ e →
    (∀ i, ‖test (T i) E‖ ≤ e) →
    ∃ H ∈ S, ∃ U : ℂ_[p]⟦X⟧, Bound ρ H (C * d) ∧ Bound ρ (U : ℂ_[p]⸨X⸩) (C * d) ∧
      Bound ρ (E - H - (U : ℂ_[p]⸨X⸩)) (C * e)

structure ContractionData (ρ C : ℝ) (S : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩) (T : ι → ℂ_[p]⸨X⸩) : Prop where
  bounded : ∀ i, Bound ρ (T i) 1
  affine : ∀ i, ∀ F ∈ S, test (T i) F = 0
  regular : ∀ i, ∀ R : ℂ_[p]⟦X⟧, test (T i) (R : ℂ_[p]⸨X⸩) = 0
  split : Decomposes ρ C S T

def SameLogs (ρ : ℝ) (T : ι → ℂ_[p]⸨X⸩) (P Q : ℂ_[p]⸨X⸩) : Prop :=
  ∀ i, ∃ u : ℂ_[p], HasLog ρ (T i) P u ∧ HasLog ρ (T i) Q u

variable {P Q F : ℂ_[p]⸨X⸩} {R : ℂ_[p]⟦X⟧}

theorem ContractionData.sameLogs_mul (sys : ContractionData ρ C S T) (h : SameLogs ρ T P Q)
    (hε : ε ≤ 1 / 2) (hf : F ∈ S) (hF : Bound ρ (F - 1) ε)
    (hR : Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) ε) :
    SameLogs ρ T (P * (R : ℂ_[p]⸨X⸩)) (Q * F) := by
  intro i
  obtain ⟨u, hx, hy⟩ := h i
  have ha : HasLog ρ (T i) F 0 :=
    log_zero_of_powers hF hε (fun m => sys.affine i _ (S.pow_mem hf m))
  have hr : HasLog ρ (T i) (R : ℂ_[p]⸨X⸩) 0 := by
    refine log_zero_of_powers hR hε (fun m => ?_)
    have he : (R : ℂ_[p]⸨X⸩) ^ m = ((R ^ m : ℂ_[p]⟦X⟧) : ℂ_[p]⸨X⸩) :=
      (PowerSeries.coe_pow R m).symm
    rw [he]
    exact sys.regular i _
  exact ⟨u + 0, hx.mul hr (sys.bounded i), hy.mul ha (sys.bounded i)⟩

theorem ContractionData.test_residual (sys : ContractionData ρ C S T) (h : SameLogs ρ T P Q)
    (hε : ε ≤ 1 / 2) (hP : Bound ρ (P - 1) ε) (hQ : Bound ρ (Q - 1) ε)
    (hf : F ∈ S) (hF : Bound ρ (F - 1) ε) (hR : Bound ρ ((R : ℂ_[p]⸨X⸩) - 1) ε)
    (hd : Bound ρ (P * (R : ℂ_[p]⸨X⸩) - Q * F) d) (i : ι) :
    ‖test (T i) (P * (R : ℂ_[p]⸨X⸩) - Q * F)‖ ≤ 2 * ε * d := by
  obtain ⟨u, hx, hy⟩ := sys.sameLogs_mul h hε hf hF hR i
  have h1 : ε ≤ 1 := hε.trans (by norm_num)
  simpa only [mul_one] using test_sub_le (sys.bounded i) (hP.mul_sub_one hR h1)
    (hQ.mul_sub_one hF h1) hd hε hx hy

end InverseContract

end
end InverseContractTest

section DiskLinearLog

/-!
A first variation of the vanishing logarithmic sums. Testing at the
rational scalars p^r suffices. No roots need to vary analytically.
-/

open Filter Topology PrincipalPart DiskLog
open scoped LaurentSeries PowerSeries
noncomputable section
namespace CuspZeros

variable {p : ℕ} [hp : Fact p.Prime] {ρ B M : ℝ}
    {f D : ℂ_[p]⸨X⸩} {c : ℂ_[p]}

theorem log_linear_bound (hf : Bound ρ f M) (hD : Bound ρ D B)
    (hc : c ≠ 0) (hsmall : ‖c‖ * M ≤ 1 / 2)
    (hv : HasLog ρ D (1 + c • f) 0) :
    ‖test D f‖ ≤ 2 * B * M * M * ‖c‖ := by
  have hx : Bound ρ (1 + c • f - 1) (‖c‖ * M) := by
    rw [add_sub_cancel_left]
    exact hf.smul c
  have hy : Bound ρ ((1 : ℂ_[p]⸨X⸩) - 1) (‖c‖ * M) := by
    rw [sub_self]
    exact (Bound.zero hf.pos).mono hx.nonneg
  have ho : HasLog ρ D 1 0 := by
    refine ⟨scaled_bounded hy (hsmall.trans_lt (by norm_num)),?_⟩
    simp only [scaled_laurent,one_pow,sub_self,smul_zero,map_zero]
    exact tendsto_const_nhds
  have h := InverseContract.test_sub_le hD hx hy hx hsmall hv ho
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_mul] at h
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)).mp
  exact h.trans (le_of_eq (by ring))

theorem log_linear (hf : Bound ρ f M) (hD : Bound ρ D B)
    (hv : ∀ᶠ r : ℕ in atTop, HasLog ρ D (1 + ((p ^ r : ℕ) : ℂ_[p]) • f) 0) :
    test D f = 0 := by
  have ht := (tendsto_exponent p).norm
  rw [norm_zero] at ht
  have hsm : ∀ᶠ r : ℕ in atTop, ‖((p ^ r : ℕ) : ℂ_[p])‖ * M ≤ 1 / 2 := by
    have h := ht.mul_const M
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).mono
      fun _ h' => le_of_lt h'
  apply norm_le_zero_iff.mp
  have ht' := ht.const_mul (2 * B * M * M)
  rw [mul_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [hsm,hv] with r hr hv'
  exact log_linear_bound hf hD (Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)) hr hv'

variable {a : ℕ → ℂ_[p]} {E : ℂ_[p]⟦X⟧} {n : ℕ}

theorem prepared_log (hE : DiskDivision.Bound ρ E M) (he : M < ρ ^ n) (hρ₁ : ρ < 1)
    (hf : parameter p ^ n * f = (PowerSeries.X ^ n + E : ℂ_[p]⟦X⟧))
    (ha : ∀ i, ‖a i‖ ≤ B) (ha₀ : a 0 = 0)
    (hv : ((DiskDivision.prepared n E).roots.map
      (ColemanLog.primitive (fun i => a (i+1)))).sum = 0) :
    HasLog ρ (differential a) f 0 := by
  have h := hasLog_factorization hE.pos hρ₁.le (DiskDivision.unitFactor_sub_one_bound hE he).le
    (hE.ratio_lt_one he) (Z := (DiskDivision.prepared n E).roots)
    (fun _ hz => (DiskDivision.root_bounds hE he hz).1) ha ha₀
  rw [←factorization_prepared hE he hf,hv,neg_zero] at h
  exact h

theorem parameter_pow (n : ℕ) : parameter p ^ n = HahnSeries.single (n : ℤ) 1 := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,HahnSeries.single_zero_one]
  | succ n ih =>
    rw [pow_succ,ih,parameter,PowerSeries.coe_X,HahnSeries.single_mul_single,
      one_mul,Nat.cast_succ]

def nextCoeffs {k : Type*} [Zero k] (b : ℕ → k) : ℕ → k
  | 0 => 0
  | i+1 => b i

theorem shifted_differential (b : ℕ → ℂ_[p]) :
    differential (nextCoeffs b) = (logSeries b : ℂ_[p]⸨X⸩) := by
  have h : PowerSeries.mk (nextCoeffs b) = logSeries b := by
    ext n
    cases n <;> simp [nextCoeffs]
  rw [differential,h]

theorem shifted_bound {b : ℕ → ℂ_[p]} (hb : ∀ i, ‖b i‖ ≤ B) :
    ∀ i, ‖nextCoeffs b i‖ ≤ B := by
  rintro (_|i)
  · rw [nextCoeffs,norm_zero]
    exact (norm_nonneg _).trans (hb 0)
  · exact hb i

end CuspZeros

end
end DiskLinearLog
