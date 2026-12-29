import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.VinogradovGeomSum
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4B: Gaussian Vaughan Identity, Prime-to-`gLambda` Bridge, and Type II Bilinear Bound

Establishes:
1. Self-contained Gaussian Vaughan identity (`gaussian_vaughan_identity`) on primary Gaussian
   integers using only `GaussianArithmetic` (no heavy BV imports).
2. Prime-to-`gLambda` comparison `heckePrimeSum_sub_gLambda_sum_le` with error `O(√X (log X)^2)`.
3. Unconditional Type II dyadic bilinear phase sum bound (`norm_bilinear_phase_sum_le`) via
   Cauchy–Schwarz + geometric sum + Vinogradov lemma, completely independent of the harmonic `k`.
4. Full Vaughan Type II minor-arc bound (`vaughanTypeIISum_bound`): for `X ≥ X_II`,
   `U = V = ⌊X^(1/6)⌋₊`, `X^(1/5) ≤ q ≤ X^(4/5)`, `Int.gcd a q = 1`, `|α - a/q| ≤ 2 / q^2`:
   `‖vaughanTypeIISum U V X k α‖ ≤ C_II * X^(49/50)`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-! ### Part 1: Angular character multiplicativity & primary invariance -/

lemma gAngChar_mul (m : ℤ) (x y : GaussianInt) :
    gAngChar m (x * y) = gAngChar m x * gAngChar m y :=
  gAngCharM_mul (4 * m) x y

lemma norm_gAngChar_le_one (m : ℤ) (z : GaussianInt) : ‖gAngChar m z‖ ≤ 1 :=
  norm_gComplexAngCharM_le_one (4 * m) (z : ℂ)

lemma gAngChar_unit_eq_one (m : ℤ) {u : GaussianInt} (hu : IsUnit u) :
    gAngChar m u = 1 := by
  have hu_mem : u ∈ gUnits := (mem_gUnits_iff u).mpr hu
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  have hI4 : (Complex.I : ℂ) ^ (4 * m) = 1 := by
    rw [zpow_mul, show (Complex.I : ℂ) ^ (4 : ℤ) = (Complex.I ^ 2) ^ 2 by norm_num, Complex.I_sq]
    norm_num
  have hneg1 : (-1 : ℂ) ^ (4 * m) = 1 := by
    rw [zpow_mul, show (-1 : ℂ) ^ (4 : ℤ) = ((-1 : ℂ) ^ 2) ^ 2 by norm_num]
    norm_num
  have hnegI : (-Complex.I : ℂ) ^ (4 * m) = 1 := by
    rw [zpow_mul, show (-Complex.I : ℂ) ^ (4 : ℤ) = ((-Complex.I) ^ 2) ^ 2 by norm_num]
    simp [Complex.I_sq]
  rcases hu_mem with rfl | rfl | rfl | rfl
  · exact gAngCharM_one (4 * m)
  · unfold gAngChar gAngCharM gComplexAngCharM
    have hne : ((-1 : GaussianInt) : ℂ) ≠ 0 := by simp
    rw [ite_eq_right hne]
    simp [hneg1]
  · unfold gAngChar
    rw [gAngCharM_gi, hI4]
  · unfold gAngChar gAngCharM gComplexAngCharM
    have hval : ((-gi : GaussianInt) : ℂ) = -Complex.I := by
      apply Complex.ext <;> simp [gi]
    have hne : ((-gi : GaussianInt) : ℂ) ≠ 0 := by rw [hval]; simp
    rw [ite_eq_right hne, hval, norm_neg, Complex.norm_I, Complex.ofReal_one, div_one, hnegI]

lemma gAngChar_primary (m : ℤ) (z : GaussianInt) :
    gAngChar m (primary z) = gAngChar m z := by
  unfold primary
  rw [gAngChar_mul, gAngChar_unit_eq_one m (primaryUnit_isUnit z), one_mul]

/-! ### Part 2: Gaussian Vaughan Identity (pure `GaussianArithmetic`) -/

private lemma gAssoc_cancel_left {a b c : GaussianInt} (ha : a ≠ 0)
    (h : Associated (a * b) (a * c)) : Associated b c := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, mul_left_cancel₀ ha ?_⟩
  linear_combination hu

private lemma gAssoc_cancel_right {a b c : GaussianInt} (hc : c ≠ 0)
    (h : Associated (a * c) (b * c)) : Associated a b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact gAssoc_cancel_left hc h

/-- Vaughan Type II left coefficient `a_U(m) = ∑_{e ∣ m, N(e) ≤ U} μ(e)`. -/
def vaughanA (U : ℕ) (m : GaussianInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ)

/-- Vaughan Type I₂ coefficient `c_{U,V}(m) = ∑_{ef = m, N(e) ≤ U, N(f) ≤ V} μ(e) Λ(f)`. -/
def vaughanC (U V : ℕ) (m : GaussianInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
    (gMu e : ℝ) * gLambda (primary (m / e))

lemma abs_vaughanA_le (U : ℕ) (m : GaussianInt) :
    |vaughanA U m| ≤ (gTau m : ℝ) := by
  unfold vaughanA
  calc |∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ)|
      ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), |(gMu e : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold gMu; split_ifs <;> simp
    _ ≤ ∑ _e ∈ gDivisors m, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_one
    _ = (gTau m : ℝ) := by simp [gTau]

lemma abs_vaughanC_le (U V : ℕ) {m : GaussianInt} (hm : m ≠ 0) :
    |vaughanC U V m| ≤ Real.log (gnorm m : ℝ) := by
  unfold vaughanC
  have hbij : ∑ e ∈ gDivisors m, gLambda (primary (m / e)) = ∑ f ∈ gDivisors m, gLambda f := by
    refine Finset.sum_bij (fun e _ => primary (m / e))
      (fun e he => cofactor_mem_gDivisors he) ?_ ?_ (fun _ _ => rfl)
    · intro e1 he1 e2 he2 heq
      have h1 := primary_mul_cofactor he1
      have h2 := primary_mul_cofactor he2
      rw [heq] at h1
      have hq0 : primary (m / e2) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors he2)).2.1
      exact primary_unique (mem_gDivisors.1 he1).2.1 (mem_gDivisors.1 he2).2.1
        (gAssoc_cancel_right hq0 (associated_iff_primary_eq.2 (h1.trans h2.symm)))
    · intro f hf
      refine ⟨primary (m / f), cofactor_mem_gDivisors hf, ?_⟩
      have h1 := primary_mul_cofactor hf
      have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hf)
      rw [primary_mul_comm] at h1
      have hq0 : primary (m / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hf))).2.1
        (mem_gDivisors.1 hf).2.1 (gAssoc_cancel_left hq0 (associated_iff_primary_eq.2 (h2.trans h1.symm)))
  calc |∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        (gMu e : ℝ) * gLambda (primary (m / e))|
      ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        |(gMu e : ℝ) * gLambda (primary (m / e))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        gLambda (primary (m / e)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (gLambda_nonneg _)]
        have hmu : |(gMu e : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
        exact mul_le_of_le_one_left (gLambda_nonneg _) hmu
    _ ≤ ∑ e ∈ gDivisors m, gLambda (primary (m / e)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => gLambda_nonneg _
    _ = ∑ f ∈ gDivisors m, gLambda f := hbij
    _ = Real.log (gnorm m : ℝ) := sum_gDivisors_gLambda hm

lemma gnorm_eq_mul_cofactor {z d : GaussianInt} (hd : d ∈ gDivisors z) :
    gnorm z = gnorm d * gnorm (primary (z / d)) := by
  rw [← gnorm_primary z, ← primary_mul_cofactor hd, gnorm_primary, gnorm_mul]

/-- Gaussian Vaughan identity for primary `z` with `U < gnorm z`, `V < gnorm z`, `1 ≤ U`. -/
theorem gaussian_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {z : GaussianInt}
    (hz : IsPrimary z) (hzU : U < gnorm z) (hzV : V < gnorm z) :
    gLambda z =
      (∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
        (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
      (∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
      (∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m))) := by
  have hz0 : z ≠ 0 := isPrimary_ne_zero hz
  have htotal : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (gMu e : ℝ) * gLambda f = gLambda z := by
    have hinner : ∀ f ∈ gDivisors z,
        ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) * gLambda f =
          if f = z then gLambda z else 0 := by
      intro f hf
      rw [← Finset.sum_mul]
      have hq0 : primary (z / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      have hmu : ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) =
          if IsUnit (primary (z / f)) then 1 else 0 := by
        have h := sum_gDivisors_gMu hq0
        have hc : (∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ)) =
            ((∑ e ∈ gDivisors (primary (z / f)), gMu e : ℤ) : ℝ) := by push_cast; rfl
        rw [hc, h]; split_ifs <;> simp
      rw [hmu]
      have hu_iff : IsUnit (primary (z / f)) ↔ f = z := by
        constructor
        · intro hu
          have h1 : primary (z / f) = 1 := primary_unique
            (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1 isPrimary_one
            (associated_one_iff_isUnit.2 hu)
          have h2 := primary_mul_cofactor hf
          rw [h1, mul_one, primary_eq_self (mem_gDivisors.1 hf).2.1, primary_eq_self hz] at h2
          exact h2
        · intro hfz
          rw [hfz, EuclideanDomain.div_self hz0, primary_eq_self isPrimary_one]
          exact isUnit_one
      by_cases hfz : f = z
      · subst hfz; simp [hu_iff.2 rfl]
      · simp [hfz, show ¬ IsUnit (primary (z / f)) from fun h => hfz (hu_iff.1 h)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [mem_gDivisors.2 ⟨hz0, hz, dvd_refl z⟩]
  have hsplit : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) * gLambda f =
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) +
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) -
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) +
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : gnorm e ≤ U <;> by_cases hf : gnorm f ≤ V
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : U < gnorm e ∧ V < gnorm f := by omega
      simp [he, hf, h1]
  have hT2 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    by_cases hfV : gnorm f ≤ V
    · simp only [ite_eq_left hfV, ← Finset.sum_mul]
      have hq0 : primary (z / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      have hnotu : ¬ IsUnit (primary (z / f)) := by
        intro hu
        have hgn := gnorm_eq_mul_cofactor hf
        rw [gnorm_unit hu, mul_one] at hgn
        omega
      have hmu : ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) = 0 := by
        have h := sum_gDivisors_gMu hq0
        have hc : (∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ)) =
            ((∑ e ∈ gDivisors (primary (z / f)), gMu e : ℤ) : ℝ) := by push_cast; rfl
        rw [hc, h, ite_eq_right hnotu]; simp
      rw [hmu, zero_mul]
    · simp [hfV]
  have hT1 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
        (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) := by
    have hext : ∀ f ∈ gDivisors z,
        ∑ e ∈ gDivisors (primary (z / f)), (if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
        ∑ e ∈ gDivisors z,
          if e ∈ gDivisors (primary (z / f)) ∧ gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0 := by
      intro f hf
      have hsub : gDivisors (primary (z / f)) ⊆ gDivisors z := fun e he => by
        refine mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 he).2.1, ?_⟩
        exact dvd_trans (mem_gDivisors.1 he).2.2 (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.2
      rw [← Finset.sum_subset hsub (fun e _ hne => by simp [hne])]
      refine Finset.sum_congr rfl fun e he => by simp [he]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm, Finset.sum_filter]
    have hinner : ∀ e ∈ gDivisors z,
        (∑ f ∈ gDivisors z,
          if e ∈ gDivisors (primary (z / f)) ∧ gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
        if gnorm e ≤ U then (gMu e : ℝ) * Real.log (gnorm (primary (z / e)) : ℝ) else 0 := by
      intro e he
      by_cases heU : gnorm e ≤ U
      · rw [ite_eq_left heU]
        have hq0 : primary (z / e) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.1
        rw [← sum_gDivisors_gLambda hq0, Finset.mul_sum]
        have hsub : gDivisors (primary (z / e)) ⊆ gDivisors z := fun f hf =>
          mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 hf).2.1,
            dvd_trans (mem_gDivisors.1 hf).2.2 (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.2⟩
        have hiff : ∀ f ∈ gDivisors z,
            e ∈ gDivisors (primary (z / f)) ↔ f ∈ gDivisors (primary (z / e)) := by
          intro f hf
          have hfe_iff : e * f ∣ z ↔ f * e ∣ z := by rw [mul_comm]
          have hL : e ∈ gDivisors (primary (z / f)) ↔ e * f ∣ z := by
            have hfq0 : primary (z / f) ≠ 0 :=
              isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
            have hf0 : f ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hf).2.1
            rw [mem_gDivisors]
            constructor
            · rintro ⟨_, _, hed⟩
              have := mul_dvd_mul_right hed f
              rw [mul_comm (primary (z / f)) f, ← (primary_associated _).dvd_iff_dvd_right,
                primary_mul_cofactor hf, (primary_associated _).dvd_iff_dvd_right] at this
              exact this
            · intro hef
              refine ⟨hfq0, (mem_gDivisors.1 he).2.1, ?_⟩
              rw [← mul_dvd_mul_iff_right hf0, mul_comm (primary (z / f)) f,
                ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor hf,
                (primary_associated _).dvd_iff_dvd_right]
              exact hef
          have hR : f ∈ gDivisors (primary (z / e)) ↔ f * e ∣ z := by
            have he0 : e ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 he).2.1
            rw [mem_gDivisors]
            constructor
            · rintro ⟨_, _, hfd⟩
              have := mul_dvd_mul_right hfd e
              rw [mul_comm (primary (z / e)) e, ← (primary_associated _).dvd_iff_dvd_right,
                primary_mul_cofactor he, (primary_associated _).dvd_iff_dvd_right] at this
              exact this
            · intro hfe
              refine ⟨hq0, (mem_gDivisors.1 hf).2.1, ?_⟩
              rw [← mul_dvd_mul_iff_right he0, mul_comm (primary (z / e)) e,
                ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor he,
                (primary_associated _).dvd_iff_dvd_right]
              exact hfe
          rw [hL, hR, hfe_iff]
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun f hf => by
            have hfz := hsub hf
            simp [heU, (hiff f hfz).2 hf]
        · intro f hfz hnf
          have hnot : ¬ e ∈ gDivisors (primary (z / f)) := fun h => hnf ((hiff f hfz).1 h)
          simp [hnot]
      · rw [ite_eq_right heU]
        exact Finset.sum_eq_zero fun f _ => by simp [heU]
    exact Finset.sum_congr rfl hinner
  have hT3 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) =
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m := by
    have hL : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        (if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) =
        ∑ p ∈ (gDivisors z).sigma (fun f => gDivisors (primary (z / f))),
          if gnorm p.2 ≤ U ∧ gnorm p.1 ≤ V then (gMu p.2 : ℝ) * gLambda p.1 else 0 := by
      rw [Finset.sum_sigma]
    have hR : ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ q ∈ ((gDivisors z).filter (fun m => gnorm m ≤ U * V)).sigma (fun m => gDivisors m),
          if gnorm q.2 ≤ U ∧ gnorm (primary (q.1 / q.2)) ≤ V then
            (gMu q.2 : ℝ) * gLambda (primary (q.1 / q.2)) else 0 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => by simp [vaughanC, Finset.sum_filter]
    rw [hL, hR, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ⟨primary (p.2 * p.1), p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hsig, heU, hfV⟩
      rcases Finset.mem_sigma.1 hsig with ⟨hfz, hef⟩
      have he0 : p.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hef).2.1
      have hf0 : p.1 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hfz).2.1
      have hmul0 : p.2 * p.1 ≠ 0 := mul_ne_zero he0 hf0
      have hm_dvd : primary (p.2 * p.1) ∣ z := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        have := mul_dvd_mul_right (mem_gDivisors.1 hef).2.2 p.1
        rw [mul_comm (primary (z / p.1)) p.1, ← (primary_associated _).dvd_iff_dvd_right,
          primary_mul_cofactor hfz, (primary_associated _).dvd_iff_dvd_right] at this
        exact this
      have hm_mem : primary (p.2 * p.1) ∈ gDivisors z :=
        mem_gDivisors.2 ⟨hz0, isPrimary_primary hmul0, hm_dvd⟩
      have hm_norm : gnorm (primary (p.2 * p.1)) ≤ U * V := by
        rw [gnorm_primary, gnorm_mul]; exact Nat.mul_le_mul heU hfV
      have he_dvd_m : p.2 ∈ gDivisors (primary (p.2 * p.1)) :=
        mem_gDivisors.2 ⟨isPrimary_ne_zero (isPrimary_primary hmul0), (mem_gDivisors.1 hef).2.1,
          by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
      have hcof : primary (primary (p.2 * p.1) / p.2) = p.1 := by
        have h1 := primary_mul_cofactor he_dvd_m
        rw [primary_eq_self (isPrimary_primary hmul0)] at h1
        exact primary_unique
          (mem_gDivisors.1 (cofactor_mem_gDivisors he_dvd_m)).2.1
          (mem_gDivisors.1 hfz).2.1
          (gAssoc_cancel_left he0 (associated_iff_primary_eq.2 h1))
      exact Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hm_mem, hm_norm⟩, he_dvd_m⟩,
        heU, by rw [hcof]; exact hfV⟩
    · intro p1 hp1 p2 hp2 heq
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1 : primary (p1.2 * p1.1) = primary (p2.2 * p2.1) := by simpa using congrArg Sigma.fst heq
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp1).1 with ⟨hf1, he1⟩
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp2).1 with ⟨hf2, _⟩
      rw [h2] at h1
      have he2_ne : p2.2 ≠ 0 := by rw [← h2]; exact isPrimary_ne_zero (mem_gDivisors.1 he1).2.1
      have hf_eq : p1.1 = p2.1 := primary_unique
        (mem_gDivisors.1 hf1).2.1 (mem_gDivisors.1 hf2).2.1
        (gAssoc_cancel_left he2_ne (associated_iff_primary_eq.2 h1))
      cases p1; cases p2; simp only at hf_eq h2; subst hf_eq; subst h2; rfl
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hsig, heU, hfV⟩
      rcases Finset.mem_sigma.1 hsig with ⟨hmf, hem⟩
      have hm_mem := (Finset.mem_filter.1 hmf).1
      let f := primary (q.1 / q.2)
      have hf_mem_m : f ∈ gDivisors q.1 := cofactor_mem_gDivisors hem
      have hf_mem_z : f ∈ gDivisors z := mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 hf_mem_m).2.1,
        dvd_trans (mem_gDivisors.1 hf_mem_m).2.2 (mem_gDivisors.1 hm_mem).2.2⟩
      have hmul_eq : primary (q.2 * f) = q.1 := by
        rw [primary_mul_cofactor hem, primary_eq_self (mem_gDivisors.1 hm_mem).2.1]
      have he_mem_zf : q.2 ∈ gDivisors (primary (z / f)) := by
        have hq0 : primary (z / f) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf_mem_z)).2.1
        have hf0 : f ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hf_mem_m).2.1
        refine mem_gDivisors.2 ⟨hq0, (mem_gDivisors.1 hem).2.1, ?_⟩
        rw [← mul_dvd_mul_iff_right hf0, mul_comm (primary (z / f)) f,
          ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor hf_mem_z,
          (primary_associated _).dvd_iff_dvd_right,
          ← (primary_associated _).dvd_iff_dvd_left, hmul_eq]
        exact (mem_gDivisors.1 hm_mem).2.2
      refine ⟨⟨f, q.2⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hf_mem_z, he_mem_zf⟩, heU, hfV⟩, ?_⟩
      cases q; simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; exact hmul_eq
    · intro p hp
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp).1 with ⟨hfz, hef⟩
      have he0 : p.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hef).2.1
      have hf0 : p.1 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hfz).2.1
      have hmul0 : p.2 * p.1 ≠ 0 := mul_ne_zero he0 hf0
      have he_dvd_m : p.2 ∈ gDivisors (primary (p.2 * p.1)) :=
        mem_gDivisors.2 ⟨isPrimary_ne_zero (isPrimary_primary hmul0), (mem_gDivisors.1 hef).2.1,
          by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
      have hcof : primary (primary (p.2 * p.1) / p.2) = p.1 := by
        have h1 := primary_mul_cofactor he_dvd_m
        rw [primary_eq_self (isPrimary_primary hmul0)] at h1
        exact primary_unique
          (mem_gDivisors.1 (cofactor_mem_gDivisors he_dvd_m)).2.1
          (mem_gDivisors.1 hfz).2.1
          (gAssoc_cancel_left he0 (associated_iff_primary_eq.2 h1))
      rw [hcof]
  have hT4 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) =
      - ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m)) := by
    have hbij : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        (if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) =
        ∑ m ∈ gDivisors z, ∑ e ∈ gDivisors m,
          if U < gnorm e ∧ V < gnorm (primary (z / m)) then
            (gMu e : ℝ) * gLambda (primary (z / m)) else 0 := by
      refine Finset.sum_bij (fun f _ => primary (z / f))
        (fun f hf => cofactor_mem_gDivisors hf) ?_ ?_ ?_
      · intro f1 hf1 f2 hf2 heq
        have h1 := primary_mul_cofactor hf1
        have h2 := primary_mul_cofactor hf2
        rw [heq] at h1
        have hq0 : primary (z / f2) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf2)).2.1
        exact primary_unique (mem_gDivisors.1 hf1).2.1 (mem_gDivisors.1 hf2).2.1
          (gAssoc_cancel_right hq0 (associated_iff_primary_eq.2 (h1.trans h2.symm)))
      · intro m hm
        refine ⟨primary (z / m), cofactor_mem_gDivisors hm, ?_⟩
        have h1 := primary_mul_cofactor hm
        have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hm)
        rw [primary_mul_comm] at h1
        have hq0 : primary (z / m) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hm)).2.1
        exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hm))).2.1
          (mem_gDivisors.1 hm).2.1 (gAssoc_cancel_left hq0 (associated_iff_primary_eq.2 (h2.trans h1.symm)))
      · intro f hf
        have hinv : primary (z / primary (z / f)) = f := by
          have h1 := primary_mul_cofactor hf
          have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hf)
          rw [primary_mul_comm] at h1
          have hq0 : primary (z / f) ≠ 0 :=
            isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hf))).2.1
            (mem_gDivisors.1 hf).2.1 (gAssoc_cancel_left hq0 (associated_iff_primary_eq.2 (h2.trans h1.symm)))
        rw [hinv]
    rw [hbij, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hmUV : U < gnorm m ∧ V < gnorm (primary (z / m))
    · rw [ite_eq_left hmUV]
      have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hm).2.1
      have hnotu : ¬ IsUnit m := by
        intro hu; rw [isUnit_iff_gnorm_eq_one] at hu; omega
      have hmu_tot : ∑ e ∈ gDivisors m, (gMu e : ℝ) = 0 := by
        have h := sum_gDivisors_gMu hm0
        have hc : (∑ e ∈ gDivisors m, (gMu e : ℝ)) = ((∑ e ∈ gDivisors m, gMu e : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hc, h, ite_eq_right hnotu]; simp
      have hpart : ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ) +
          ∑ e ∈ (gDivisors m).filter (fun e => ¬ gnorm e ≤ U), (gMu e : ℝ) = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not, hmu_tot]
      have hgt : ∑ e ∈ gDivisors m, (if U < gnorm e ∧ V < gnorm (primary (z / m)) then
          (gMu e : ℝ) * gLambda (primary (z / m)) else 0) =
          (∑ e ∈ (gDivisors m).filter (fun e => ¬ gnorm e ≤ U), (gMu e : ℝ)) *
            gLambda (primary (z / m)) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : (U < gnorm e ∧ V < gnorm (primary (z / m))) ↔ ¬ gnorm e ≤ U :=
          ⟨fun h => by omega, fun h => ⟨by omega, hmUV.2⟩⟩
        by_cases h : ¬ gnorm e ≤ U
        · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
      rw [hgt]
      unfold vaughanA
      have hmul0 := congrArg (fun x => x * gLambda (primary (z / m))) hpart
      rw [add_mul, zero_mul] at hmul0
      linarith only [hmul0]
    · rw [ite_eq_right hmUV]
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : gnorm e ≤ gnorm m :=
        gnorm_le_of_dvd (isPrimary_ne_zero (mem_gDivisors.1 hm).2.1) (mem_gDivisors.1 he).2.2
      have hfalse : ¬ (U < gnorm e ∧ V < gnorm (primary (z / m))) := by
        rintro ⟨h1, h2⟩; exact hmUV ⟨by omega, h2⟩
      simp [hfalse]
  rw [← htotal, hsplit, hT1, hT2, hT3, hT4]
  ring

/-! ### Part 3: Ball cardinality & prime-to-`gLambda` comparison -/

/-- Simple cardinality bound `(gPrimaryBall N).card ≤ 2 * N` for all `N : ℕ`. -/
lemma card_gPrimaryBall_le (N : ℕ) : (gPrimaryBall N).card ≤ 2 * N := by
  let emb : GaussianInt → ℕ × ℕ := fun z => (z.re.toNat, z.im.toNat)
  have hmaps : (gPrimaryBall N).image emb ⊆ Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 0 (Nat.sqrt N) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    obtain ⟨hprim, hle⟩ := mem_gPrimaryBall.mp hz
    have hre_pos : 0 < z.re := hprim.1
    have him_nn : 0 ≤ z.im := hprim.2
    have hre_sq : z.re.toNat ^ 2 ≤ N := by
      have h1 := gnorm_eq_int z
      have h2 : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg hre_pos.le
      have h3 : ((z.re.toNat ^ 2 : ℕ) : ℤ) ≤ (N : ℤ) := by
        push_cast; rw [h2]; nlinarith [sq_nonneg z.im]
      exact_mod_cast h3
    have him_sq : z.im.toNat ^ 2 ≤ N := by
      have h1 := gnorm_eq_int z
      have h2 : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg him_nn
      have h3 : ((z.im.toNat ^ 2 : ℕ) : ℤ) ≤ (N : ℤ) := by
        push_cast; rw [h2]; nlinarith [sq_nonneg z.re]
      exact_mod_cast h3
    have hre1 : 1 ≤ z.re.toNat := by
      have h2 : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg hre_pos.le
      omega
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hre1, Nat.le_sqrt.mpr (by simpa [sq] using hre_sq)⟩,
            ⟨Nat.zero_le _, Nat.le_sqrt.mpr (by simpa [sq] using him_sq)⟩⟩
  have hinj : Set.InjOn emb (gPrimaryBall N : Set GaussianInt) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hp1 := (mem_gPrimaryBall.mp hz₁).1
    have hp2 := (mem_gPrimaryBall.mp hz₂).1
    have hre1 : (z₁.re.toNat : ℤ) = z₁.re := Int.toNat_of_nonneg hp1.1.le
    have hre2 : (z₂.re.toNat : ℤ) = z₂.re := Int.toNat_of_nonneg hp2.1.le
    have him1 : (z₁.im.toNat : ℤ) = z₁.im := Int.toNat_of_nonneg hp1.2
    have him2 : (z₂.im.toNat : ℤ) = z₂.im := Int.toNat_of_nonneg hp2.2
    have h1 : z₁.re.toNat = z₂.re.toNat := (Prod.mk.inj heq).1
    have h2 : z₁.im.toNat = z₂.im.toNat := (Prod.mk.inj heq).2
    exact Zsqrtd.ext (by omega) (by omega)
  have hcard : (gPrimaryBall N).card ≤ Nat.sqrt N * (Nat.sqrt N + 1) := by
    calc (gPrimaryBall N).card = ((gPrimaryBall N).image emb).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 0 (Nat.sqrt N)).card := Finset.card_le_card hmaps
      _ = Nat.sqrt N * (Nat.sqrt N + 1) := by simp [Finset.card_product, Nat.card_Icc]
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hleN : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  nlinarith

/-- Elementary bound `(Nat.log 2 n : ℝ) ≤ 2 * Real.log n` for `n ≥ 2`. -/
lemma natLog2_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at this
    linarith
  nlinarith

/-- Comparison between `heckePrimeSum k X α` and `(1/2) * ∑_{z ∈ gPrimaryBall (2*X)} gLambda z * gAngChar (2k) z * phase α (gnorm z)`. -/
theorem heckePrimeSum_sub_gLambda_sum_le {X : ℕ} (hX : 4 ≤ X) (k : ℕ) (α : ℝ) :
    ‖heckePrimeSum k X α -
      ((1 / 2 : ℝ) : ℂ) * ∑ z ∈ gPrimaryBall (2 * X),
        ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖ ≤
      10 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2 := by
  let S_split := (gPrimaryPrimes (2 * X)).filter (fun z => gnorm z ∈ PSet X)
  have hsub : S_split ⊆ gPrimaryBall (2 * X) := fun z hz => by
    have h1 := mem_gPrimaryPrimes.mp (Finset.mem_filter.mp hz).1
    exact mem_gPrimaryBall.mpr ⟨h1.1.1, h1.2⟩
  have hS_eq : heckePrimeSum k X α =
      ((1 / 2 : ℝ) : ℂ) * ∑ z ∈ S_split,
        ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z) := by
    unfold heckePrimeSum
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hpp := (mem_gPrimaryPrimes.mp (Finset.mem_filter.mp hz).1).1
    rw [gLambda_prime hpp]
  rw [hS_eq, ← mul_sub, ← Finset.sum_sdiff hsub]
  have hdiff_eq : (∑ z ∈ S_split, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) -
      ((∑ z ∈ gPrimaryBall (2 * X) \ S_split, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) +
       (∑ z ∈ S_split, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z))) =
      -(∑ z ∈ gPrimaryBall (2 * X) \ S_split, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) := by ring
  rw [hdiff_eq, norm_mul, norm_neg]
  have hhalf_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf_norm]
  let E := (gPrimaryBall (2 * X) \ S_split).filter (fun z => gLambda z ≠ 0)
  have hsum_E : (∑ z ∈ gPrimaryBall (2 * X) \ S_split,
      ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) =
      ∑ z ∈ E, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot => ?_
    have h0 : gLambda z = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hz, hne⟩)
    simp [h0]
  rw [hsum_E]
  -- Cover `E` by `{gOnePlusI} ∪ inert primes ∪ proper prime powers`
  let E₁ : Finset GaussianInt := {gOnePlusI}
  let E₂ : Finset GaussianInt := (Finset.Icc 1 (Nat.sqrt (2 * X))).image (fun q : ℕ => (q : GaussianInt))
  let E₃ : Finset GaussianInt :=
    (gPrimaryBall (Nat.sqrt (2 * X)) ×ˢ Finset.Icc 2 (Nat.log 2 (2 * X))).image
      (fun pr => primary (pr.1 ^ pr.2))
  have hE_sub : E ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hdiff, hlam_ne⟩
    rcases Finset.mem_sdiff.mp hdiff with ⟨hball, hnot_split⟩
    obtain ⟨hprim, hgn_le⟩ := mem_gPrimaryBall.mp hball
    have hz0 : z ≠ 0 := isPrimary_ne_zero hprim
    -- Extract the prime `p ∈ gPrimeFactors z` with `z = primary (p ^ gVal z p)`
    have hex : ∃ p ∈ gPrimeFactors z, z = primary (p ^ gVal z p) := by
      by_contra hno
      push Not at hno
      apply hlam_ne
      unfold gLambda
      exact Finset.sum_eq_zero fun p hp => ite_eq_right (hno p hp)
    obtain ⟨p, hp_mem, hzeq⟩ := hex
    have hpp : IsPrimaryPrime p := (mem_gPrimeFactors.mp hp_mem).2.1
    have hdvd : p ∣ z := (mem_gPrimeFactors.mp hp_mem).2.2
    have hr1 : 1 ≤ gVal z p := (gVal_pos_iff hz0 hpp.2).mpr hdvd
    set r := gVal z p
    have hgn_eq : gnorm z = gnorm p ^ r := by rw [hzeq, gnorm_primary, gnorm_pow]
    by_cases hr_one : r = 1
    · have hzp : z = p := by rw [hzeq, hr_one, pow_one, primary_eq_self hpp.1]
      rw [hzp] at hnot_split hgn_le ⊢
      rcases primaryPrime_dichotomy hpp with rfl | ⟨hpr, hmod⟩ | ⟨q, hq, _, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · exfalso
        apply hnot_split
        refine Finset.mem_filter.mpr ⟨mem_gPrimaryPrimes.mpr ⟨hpp, hgn_le⟩, ?_⟩
        unfold PSet
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hgn_le⟩, hpr, hmod⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq.pos, ?_⟩, rfl⟩
        rw [gnorm_natCast] at hgn_le
        exact Nat.le_sqrt.mpr (by simpa [sq] using hgn_le)
    · have hr2 : 2 ≤ r := by omega
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨?_, ?_⟩, hzeq.symm⟩)
      · refine mem_gPrimaryBall.mpr ⟨hpp.1, Nat.le_sqrt.mpr ?_⟩
        have hsq : gnorm p ^ 2 ≤ gnorm p ^ r := Nat.pow_le_pow_right (by have := gnorm_prime_ge_two hpp.2; omega) hr2
        simpa [sq] using hsq.trans (hgn_eq ▸ hgn_le)
      · refine Finset.mem_Icc.mpr ⟨hr2, Nat.le_log_of_pow_le (by norm_num) ?_⟩
        have h2r : 2 ^ r ≤ gnorm p ^ r := Nat.pow_le_pow_left (gnorm_prime_ge_two hpp.2) r
        exact h2r.trans (hgn_eq ▸ hgn_le)
  have hE_card : (E.card : ℝ) ≤ 1 + Real.sqrt ((2 * X : ℕ) : ℝ) +
      4 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    have hc1 : E₁.card = 1 := Finset.card_singleton _
    have hc2 : E₂.card ≤ Nat.sqrt (2 * X) :=
      (Finset.card_image_le).trans (by simp [Nat.card_Icc])
    have hc3 : E₃.card ≤ 2 * Nat.sqrt (2 * X) * Nat.log 2 (2 * X) := by
      calc E₃.card ≤ (gPrimaryBall (Nat.sqrt (2 * X)) ×ˢ Finset.Icc 2 (Nat.log 2 (2 * X))).card :=
            Finset.card_image_le
        _ = (gPrimaryBall (Nat.sqrt (2 * X))).card * (Finset.Icc 2 (Nat.log 2 (2 * X))).card :=
            Finset.card_product _ _
        _ ≤ (2 * Nat.sqrt (2 * X)) * (Nat.log 2 (2 * X)) := by
            refine Nat.mul_le_mul (card_gPrimaryBall_le _) ?_
            rw [Nat.card_Icc]; omega
    have hcardN : E.card ≤ 1 + Nat.sqrt (2 * X) + 2 * Nat.sqrt (2 * X) * Nat.log 2 (2 * X) := by
      have hu1 := Finset.card_union_le (E₁ ∪ E₂) E₃
      have hu2 := Finset.card_union_le E₁ E₂
      have hsub_c := Finset.card_le_card hE_sub
      omega
    have hsqrt_le : (Nat.sqrt (2 * X) : ℝ) ≤ Real.sqrt ((2 * X : ℕ) : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (2 * X))
    have hlog2 := natLog2_le_two_log (n := 2 * X) (by omega)
    have hcardR : (E.card : ℝ) ≤ 1 + (Nat.sqrt (2 * X) : ℝ) +
        2 * (Nat.sqrt (2 * X) : ℝ) * (Nat.log 2 (2 * X) : ℝ) := by exact_mod_cast hcardN
    have hmul_le : 2 * (Nat.sqrt (2 * X) : ℝ) * (Nat.log 2 (2 * X) : ℝ) ≤
        2 * Real.sqrt ((2 * X : ℕ) : ℝ) * (2 * Real.log ((2 * X : ℕ) : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hlog2
        (Nat.cast_nonneg _) (by positivity)
    linarith
  have hlog_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
  have hterm_bd : ∀ z ∈ E,
      ‖((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖ ≤
        Real.log ((2 * X : ℕ) : ℝ) := by
    intro z hz
    have hball := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
    obtain ⟨hprim, hle⟩ := mem_gPrimaryBall.mp hball
    have hz0 : z ≠ 0 := isPrimary_ne_zero hprim
    have hgn_pos : 0 < gnorm z := (gnorm_pos_iff z).mpr hz0
    rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gLambda_nonneg z)]
    calc gLambda z * ‖gAngChar (2 * (k : ℤ)) z‖
        ≤ gLambda z * 1 := mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (gLambda_nonneg z)
      _ = gLambda z := mul_one _
      _ ≤ Real.log (gnorm z : ℝ) := gLambda_le_log_gnorm hz0
      _ ≤ Real.log ((2 * X : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast hgn_pos) (by exact_mod_cast hle)
  have hsum_bd : ‖∑ z ∈ E, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖ ≤
      (E.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    calc ‖∑ z ∈ E, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖
        ≤ ∑ z ∈ E, ‖((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ E, Real.log ((2 * X : ℕ) : ℝ) := Finset.sum_le_sum hterm_bd
      _ = (E.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by simp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((2 * X : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    norm_num; exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hE_simp : (E.card : ℝ) ≤ 6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) := by
    nlinarith
  calc (1 / 2 : ℝ) * ‖∑ z ∈ E, ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)‖
      ≤ (1 / 2 : ℝ) * ((E.card : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((6 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1)) *
          (Real.log ((2 * X : ℕ) : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hE_simp (by linarith) hlog_nn (by positivity)) (by norm_num)
    _ ≤ 10 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2 := by
        have : 0 ≤ Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2 := by positivity
        nlinarith

/-! ### Part 4: Unconditional Type II Bilinear Phase Sum Bound -/

/-- **Type II Bilinear Phase Sum Bound**: For any `M, N ≥ 1`, `|α - a/q| ≤ 2 / q^2`, `(a, q) = 1`,
bounded complex weights `u_coeff`, `v_coeff`:
`‖∑_{u ∈ (M, 2M]} ∑_{v ∈ (N, 2N], uv ≤ 2X} u_coeff u * v_coeff v * e(α u v)‖^2 ≤`
`33 * B_u^2 * B_v^2 * M * N * (N / q + 1) * (M + q * (log q + 1))`. -/
theorem norm_bilinear_phase_sum_le
    {X M N q : ℕ} {a : ℤ} {α : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2))
    (u_coeff v_coeff : ℕ → ℂ) {B_u B_v : ℝ} (hBu : 0 ≤ B_u) (hBv : 0 ≤ B_v)
    (hu_bd : ∀ u ∈ Finset.Ioc M (2 * M), ‖u_coeff u‖ ≤ B_u)
    (hv_bd : ∀ v ∈ Finset.Ioc N (2 * N), ‖v_coeff v‖ ≤ B_v) :
    ‖∑ u ∈ Finset.Ioc M (2 * M), u_coeff u *
        ∑ v ∈ (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X),
          v_coeff v * phase α (u * v)‖ ^ 2 ≤
      33 * B_u ^ 2 * B_v ^ 2 * (M : ℝ) * (N : ℝ) *
        ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
  let I_u := Finset.Ioc M (2 * M)
  let I_v := Finset.Ioc N (2 * N)
  let Vsum : ℕ → ℂ := fun u =>
    ∑ v ∈ I_v.filter (fun v => u * v ≤ 2 * X), v_coeff v * phase α (u * v)
  have hIu_card : I_u.card = M := by simp [I_u, Nat.card_Ioc]; omega
  have hIv_card : I_v.card = N := by simp [I_v, Nat.card_Ioc]; omega
  -- Step 1: Cauchy–Schwarz in `u ∈ I_u`
  have hCS : ‖∑ u ∈ I_u, u_coeff u * Vsum u‖ ^ 2 ≤
      (∑ u ∈ I_u, ‖u_coeff u‖ ^ 2) * (∑ u ∈ I_u, ‖Vsum u‖ ^ 2) := by
    have htri : ‖∑ u ∈ I_u, u_coeff u * Vsum u‖ ≤ ∑ u ∈ I_u, ‖u_coeff u‖ * ‖Vsum u‖ := by
      calc ‖∑ u ∈ I_u, u_coeff u * Vsum u‖
          ≤ ∑ u ∈ I_u, ‖u_coeff u * Vsum u‖ := norm_sum_le _ _
        _ = ∑ u ∈ I_u, ‖u_coeff u‖ * ‖Vsum u‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).mpr htri
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq I_u (fun u => ‖u_coeff u‖) (fun u => ‖Vsum u‖))
  have hU_sq : (∑ u ∈ I_u, ‖u_coeff u‖ ^ 2) ≤ (M : ℝ) * B_u ^ 2 := by
    calc (∑ u ∈ I_u, ‖u_coeff u‖ ^ 2)
        ≤ ∑ _u ∈ I_u, B_u ^ 2 := Finset.sum_le_sum fun u hu =>
            (sq_le_sq₀ (norm_nonneg _) hBu).mpr (hu_bd u hu)
      _ = (I_u.card : ℝ) * B_u ^ 2 := by simp
      _ = (M : ℝ) * B_u ^ 2 := by rw [hIu_card]
  -- Step 2: Expand `∑_{u ∈ I_u} ‖Vsum u‖^2` and swap `u` inside `(v₁, v₂)`
  have hV_expand : (∑ u ∈ I_u, ‖Vsum u‖ ^ 2) =
      (∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
        v_coeff v₁ * starRingEnd ℂ (v_coeff v₂) *
          ∑ u ∈ I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X),
            phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂))).re := by
    have hper_u : ∀ u ∈ I_u, (‖Vsum u‖ ^ 2 : ℝ) =
        (∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
          if u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X then
            v_coeff v₁ * starRingEnd ℂ (v_coeff v₂) *
              (phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂)))
          else 0).re := by
      intro u _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (Vsum u)), ← Complex.mul_conj]
      congr 1
      dsimp only [Vsum]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      by_cases h1 : u * v₁ ≤ 2 * X
      · rw [ite_eq_left h1]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        by_cases h2 : u * v₂ ≤ 2 * X
        · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, map_mul]; ring
        · simp [h1, h2]
      · rw [ite_eq_right h1]
        symm; exact Finset.sum_eq_zero fun v₂ _ => by simp [h1]
    rw [Finset.sum_congr rfl hper_u, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  -- Bound the inner `u`-sum for each `(v₁, v₂) ∈ I_v ×ˢ I_v`
  have hinner_u : ∀ v₁ ∈ I_v, ∀ v₂ ∈ I_v,
      ‖∑ u ∈ I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X),
        phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂))‖ ≤
        minGeom (M : ℝ) (α * ((if v₂ ≤ v₁ then v₁ - v₂ else v₂ - v₁ : ℕ) : ℝ)) := by
    intro v₁ hv₁ v₂ hv₂
    have hv1_pos : 1 ≤ v₁ := by have := (Finset.mem_Ioc.mp hv₁).1; omega
    have hv2_pos : 1 ≤ v₂ := by have := (Finset.mem_Ioc.mp hv₂).1; omega
    have hmax_pos : 0 < max v₁ v₂ := by omega
    have hfilt_eq : I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X) =
        Finset.Icc (M + 1) (min (2 * M) (2 * X / max v₁ v₂)) := by
      ext u
      simp only [I_u, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, le_min_iff]
      have hiff : u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X ↔ u ≤ 2 * X / max v₁ v₂ := by
        rw [Nat.le_div_iff_mul_le hmax_pos]
        rcases le_total v₁ v₂ with hle | hle
        · rw [max_eq_right hle]
          exact ⟨fun h => h.2, fun h => ⟨(Nat.mul_le_mul_left u hle).trans h, h⟩⟩
        · rw [max_eq_left hle]
          exact ⟨fun h => h.1, fun h => ⟨h, (Nat.mul_le_mul_left u hle).trans h⟩⟩
      rw [hiff]; omega
    rw [hfilt_eq]
    have hcard_le : ((Finset.Icc (M + 1) (min (2 * M) (2 * X / max v₁ v₂))).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : min (2 * M) (2 * X / max v₁ v₂) + 1 - (M + 1) ≤ M)
    by_cases hle : v₂ ≤ v₁
    · rw [ite_eq_left hle]
      have hph : ∀ u : ℕ, phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂)) =
          phase (α * ((v₁ - v₂ : ℕ) : ℝ)) u := by
        intro u
        unfold phase
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hle]
        push_cast; ring
      simp_rw [hph]
      exact norm_geom_phase_sum_le _ _ _ hcard_le
    · rw [ite_eq_right hle]
      have hlt : v₁ ≤ v₂ := by omega
      have hph : ∀ u : ℕ, phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂)) =
          starRingEnd ℂ (phase (α * ((v₂ - v₁ : ℕ) : ℝ)) u) := by
        intro u
        unfold phase
        rw [← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hlt]
        push_cast; ring
      simp_rw [hph, ← map_sum, Complex.norm_conj]
      exact norm_geom_phase_sum_le _ _ _ hcard_le
  -- Bound the double sum over `(v₁, v₂) ∈ I_v ×ˢ I_v`
  have hV_bd : (∑ u ∈ I_u, ‖Vsum u‖ ^ 2) ≤
      B_v ^ 2 * ((N : ℝ) * (M : ℝ) +
        2 * (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ))) := by
    rw [hV_expand]
    calc (∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
            v_coeff v₁ * starRingEnd ℂ (v_coeff v₂) *
              ∑ u ∈ I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X),
                phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂))).re
        ≤ ‖∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
            v_coeff v₁ * starRingEnd ℂ (v_coeff v₂) *
              ∑ u ∈ I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X),
                phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂))‖ := Complex.re_le_norm _
      _ ≤ ∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
            ‖v_coeff v₁ * starRingEnd ℂ (v_coeff v₂) *
              ∑ u ∈ I_u.filter (fun u => u * v₁ ≤ 2 * X ∧ u * v₂ ≤ 2 * X),
                phase α (u * v₁) * starRingEnd ℂ (phase α (u * v₂))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ v₁ ∈ I_v, ∑ v₂ ∈ I_v,
            B_v ^ 2 * minGeom (M : ℝ) (α * ((if v₂ ≤ v₁ then v₁ - v₂ else v₂ - v₁ : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun v₂ hv₂ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 : ‖v_coeff v₁‖ * ‖v_coeff v₂‖ ≤ B_v ^ 2 := by
            rw [sq]; exact mul_le_mul (hv_bd v₁ hv₁) (hv_bd v₂ hv₂) (norm_nonneg _) hBv
          exact mul_le_mul h1 (hinner_u v₁ hv₁ v₂ hv₂) (norm_nonneg _) (sq_nonneg B_v)
      _ = B_v ^ 2 * ∑ p ∈ I_v ×ˢ I_v,
            minGeom (M : ℝ) (α * ((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1 : ℕ) : ℝ)) := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ B_v ^ 2 * ((N : ℝ) * (M : ℝ) +
            2 * (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B_v)
          -- Split `I_v ×ˢ I_v` into `p.1 = p.2`, `p.2 < p.1`, `p.1 < p.2`
          let f := fun p : ℕ × ℕ =>
            minGeom (M : ℝ) (α * ((if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1 : ℕ) : ℝ))
          rw [← Finset.sum_filter_add_sum_filter_not (I_v ×ˢ I_v) (fun p => p.1 = p.2),
            ← Finset.sum_filter_add_sum_filter_not ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)) (fun p => p.2 < p.1)]
          have hdiag_le : (∑ p ∈ (I_v ×ˢ I_v).filter (fun p => p.1 = p.2), f p) ≤ (N : ℝ) * (M : ℝ) := by
            have hbij : (I_v ×ˢ I_v).filter (fun p => p.1 = p.2) = I_v.image (fun v => (v, v)) := by
              ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
              exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨v, hv, h1, h2⟩ => ⟨⟨h1 ▸ hv, h2 ▸ hv⟩, h1.symm.trans h2⟩⟩
            rw [hbij, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
            calc (∑ v ∈ I_v, f (v, v)) ≤ ∑ _v ∈ I_v, (M : ℝ) := Finset.sum_le_sum fun v _ => minGeom_le_left _ _
              _ = (N : ℝ) * (M : ℝ) := by simp [hIv_card]
          have hoff1_le : (∑ p ∈ ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.2 < p.1), f p) ≤
              (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ)) := by
            let P1 := ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.2 < p.1)
            have hmaps : ∀ p ∈ P1, p.1 - p.2 ∈ Finset.Icc 1 N := by
              intro ⟨v₁, v₂⟩ hp
              simp only [P1, I_v, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp
              rw [Finset.mem_Icc]; omega
            rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
            refine Finset.sum_le_sum fun h _ => ?_
            have hfib_card : (P1.filter (fun p => p.1 - p.2 = h)).card ≤ N := by
              have hinj : Set.InjOn Prod.snd ((P1.filter (fun p => p.1 - p.2 = h)) : Set (ℕ × ℕ)) := by
                intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hbeq
                dsimp only at hbeq
                have hm1 := Finset.mem_filter.mp h1
                have hm2 := Finset.mem_filter.mp h2
                have hl1 : b₁ < a₁ := (Finset.mem_filter.mp hm1.1).2
                have hl2 : b₂ < a₂ := (Finset.mem_filter.mp hm2.1).2
                have haeq : a₁ = a₂ := by omega
                exact Prod.ext haeq hbeq
              have himg : (P1.filter (fun p => p.1 - p.2 = h)).image Prod.snd ⊆ I_v := by
                intro b hb
                rcases Finset.mem_image.mp hb with ⟨⟨a, b'⟩, hp, rfl⟩
                exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2
              calc (P1.filter (fun p => p.1 - p.2 = h)).card
                  = ((P1.filter (fun p => p.1 - p.2 = h)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ I_v.card := Finset.card_le_card himg
                _ = N := hIv_card
            have hconst : ∑ p ∈ P1.filter (fun p => p.1 - p.2 = h), f p =
                ((P1.filter (fun p => p.1 - p.2 = h)).card : ℝ) * minGeom (M : ℝ) (α * (h : ℝ)) := by
              have hval : ∀ p ∈ P1.filter (fun p => p.1 - p.2 = h), f p = minGeom (M : ℝ) (α * (h : ℝ)) := by
                intro ⟨a, b⟩ hp
                have hm := Finset.mem_filter.mp hp
                have hl : b < a := (Finset.mem_filter.mp hm.1).2
                dsimp only [f]
                rw [ite_eq_left hl.le, hm.2]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
            rw [hconst]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card) (minGeom_nonneg (Nat.cast_nonneg M) _)
          have hoff2_le : (∑ p ∈ ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.2 < p.1), f p) ≤
              (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ)) := by
            let P2 := ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.2 < p.1)
            let P1 := ((I_v ×ˢ I_v).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.2 < p.1)
            have heq_swap : (∑ p ∈ P2, f p) = ∑ p ∈ P1, f p := by
              refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro ⟨a, b⟩ hp
                simp only [P2, P1, Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, fun h => hp.1.2 h.symm⟩, by omega⟩
              · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro ⟨a, b⟩ hp
                refine ⟨(b, a), ?_, rfl⟩
                simp only [P2, P1, Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, fun h => hp.1.2 h.symm⟩, by omega⟩
              · intro ⟨a, b⟩ hp
                simp only [P2, Finset.mem_filter] at hp
                have hlt : a < b := by omega
                dsimp only [f]
                rw [ite_eq_right (by omega : ¬ b ≤ a), ite_eq_left hlt.le]
            rw [heq_swap]
            exact hoff1_le
          linarith
  -- Step 3: Apply Vinogradov lemma and combine
  have hvino := vinogradov_minGeom_sum_le hq hcop happrox N (Nat.cast_nonneg M)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  have hNq1 : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) := by positivity
    linarith
  have hMq : (M : ℝ) ≤ (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have : 0 ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by positivity
    linarith
  have hV_final : (∑ u ∈ I_u, ‖Vsum u‖ ^ 2) ≤
      33 * B_v ^ 2 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
    have hM_le : (M : ℝ) ≤ ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
      calc (M : ℝ) = 1 * (M : ℝ) := (one_mul _).symm
        _ ≤ ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
            mul_le_mul hNq1 hMq (Nat.cast_nonneg M) (by positivity)
    have hbrack : (N : ℝ) * (M : ℝ) + 2 * (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ)) ≤
        33 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
      have h1 : 2 * (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ)) ≤
          32 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hvino (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
        linarith
      have h2 : (N : ℝ) * (M : ℝ) ≤
          (N : ℝ) * (((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg N)
      linarith
    calc (∑ u ∈ I_u, ‖Vsum u‖ ^ 2)
        ≤ B_v ^ 2 * ((N : ℝ) * (M : ℝ) +
            2 * (N : ℝ) * ∑ h ∈ Finset.Icc 1 N, minGeom (M : ℝ) (α * (h : ℝ))) := hV_bd
      _ ≤ B_v ^ 2 * (33 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) *
            ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hbrack (sq_nonneg B_v)
      _ = 33 * B_v ^ 2 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) *
            ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by ring
  calc ‖∑ u ∈ I_u, u_coeff u * Vsum u‖ ^ 2
      ≤ (∑ u ∈ I_u, ‖u_coeff u‖ ^ 2) * (∑ u ∈ I_u, ‖Vsum u‖ ^ 2) := hCS
    _ ≤ ((M : ℝ) * B_u ^ 2) * (33 * B_v ^ 2 * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) *
          ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1))) :=
        mul_le_mul hU_sq hV_final (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 33 * B_u ^ 2 * B_v ^ 2 * (M : ℝ) * (N : ℝ) *
          ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by ring

/-! ### Part 5: Full Vaughan Type II Sum Bound on Large-`q` Minor Arcs -/

/-- Vaughan Type II Gaussian sum for parameters `(U, V, X, k, α)`. -/
def vaughanTypeIISum (U V X k : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (gPrimaryBall (2 * X)).filter (fun m => U < gnorm m),
    ∑ n ∈ (gPrimaryBall (2 * X / gnorm m)).filter (fun n => V < gnorm n),
      ((vaughanA U m * gLambda n : ℝ) : ℂ) *
        gAngChar (2 * (k : ℤ)) (m * n) * phase α (gnorm (m * n))

/-- Exact grouping of `vaughanTypeIISum` by `(u, v) = (gnorm m, gnorm n)`. -/
lemma vaughanTypeIISum_eq_norm_bilinear (U V X k : ℕ) (α : ℝ) :
    vaughanTypeIISum U V X k α =
      ∑ u ∈ Finset.Ioc U (2 * X),
        (∑ m ∈ (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u),
          ((vaughanA U m : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) m) *
        ∑ v ∈ (Finset.Ioc V (2 * X)).filter (fun v => u * v ≤ 2 * X),
          (∑ n ∈ (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v),
            ((gLambda n : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) n) * phase α (u * v) := by
  unfold vaughanTypeIISum
  have hmaps_m : ∀ m ∈ (gPrimaryBall (2 * X)).filter (fun m => U < gnorm m),
      gnorm m ∈ Finset.Ioc U (2 * X) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hb, hU⟩
    exact Finset.mem_Ioc.mpr ⟨hU, (mem_gPrimaryBall.mp hb).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_pos : 0 < u := by have := (Finset.mem_Ioc.mp hu).1; omega
  have hfib_m : ((gPrimaryBall (2 * X)).filter (fun m => U < gnorm m)).filter (fun m => gnorm m = u) =
      (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u) := by
    ext m; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hb, _⟩, hgn⟩ => ⟨hb, hgn⟩, fun ⟨hb, hgn⟩ => ⟨⟨hb, hgn ▸ (Finset.mem_Ioc.mp hu).1⟩, hgn⟩⟩
  rw [hfib_m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_gn : gnorm m = u := (Finset.mem_filter.mp hm).2
  have hmaps_n : ∀ n ∈ (gPrimaryBall (2 * X / gnorm m)).filter (fun n => V < gnorm n),
      gnorm n ∈ (Finset.Ioc V (2 * X)).filter (fun v => u * v ≤ 2 * X) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hbn, hV⟩
    have hgn_le : gnorm n ≤ 2 * X / u := hm_gn ▸ (mem_gPrimaryBall.mp hbn).2
    have hmul_le : u * gnorm n ≤ 2 * X := by
      have := (Nat.le_div_iff_mul_le hu_pos).mp hgn_le
      linarith [mul_comm (gnorm n) u]
    have hle2X : gnorm n ≤ 2 * X := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hV, hle2X⟩, hmul_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv_mem := Finset.mem_filter.mp hv
  have hv_V : V < v := (Finset.mem_Ioc.mp hv_mem.1).1
  have huv_le : u * v ≤ 2 * X := hv_mem.2
  have hfib_n : ((gPrimaryBall (2 * X / gnorm m)).filter (fun n => V < gnorm n)).filter (fun n => gnorm n = v) =
      (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v) := by
    ext n
    simp only [Finset.mem_filter, mem_gPrimaryBall]
    constructor
    · rintro ⟨⟨⟨hpn, _⟩, _⟩, hgn⟩
      exact ⟨⟨hpn, hgn ▸ (Finset.mem_Ioc.mp hv_mem.1).2⟩, hgn⟩
    · rintro ⟨⟨hpn, _⟩, hgn⟩
      refine ⟨⟨⟨hpn, ?_⟩, hgn ▸ hv_V⟩, hgn⟩
      rw [hm_gn, hgn, Nat.le_div_iff_mul_le hu_pos, mul_comm]
      exact huv_le
  rw [hfib_n, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_gn : gnorm n = v := (Finset.mem_filter.mp hn).2
  rw [gAngChar_mul, gnorm_mul, hm_gn, hn_gn]
  push_cast; ring

/-- Elementary log bound: `Real.log u ≤ 200 * u ^ (1 / 200)` for `u > 0`. -/
private lemma log_le_200_rpow {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 200 * u ^ (1 / 200 : ℝ) := by
  have hpos : 0 < u ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hu _
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hu] at h1
  linarith

private lemma dyadic_Ioc_cover_disj {U X : ℕ} (hU : 1 ≤ U) :
    Set.PairwiseDisjoint (Finset.range (Nat.log 2 (2 * X) + 1) : Set ℕ)
      (fun i => Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i))) ∧
    ∀ x ∈ Finset.Ioc U (2 * X),
      x ∈ (Finset.range (Nat.log 2 (2 * X) + 1)).biUnion
        (fun i => Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i))) := by
  constructor
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_Ioc] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
        calc 2 * 2 ^ i = 2 ^ (i + 1) := by ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (U * 2 ^ i) ≤ U * 2 ^ j := by nlinarith
      omega
    · have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
        calc 2 * 2 ^ j = 2 ^ (j + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      have : 2 * (U * 2 ^ j) ≤ U * 2 ^ i := by nlinarith
      omega
  · intro x hx
    rw [Finset.mem_Ioc] at hx
    let i := Nat.log 2 ((x - 1) / U)
    have hpos_q : 1 ≤ (x - 1) / U := Nat.div_pos (by omega) (by omega)
    have hpow_le : 2 ^ i ≤ (x - 1) / U := Nat.pow_log_le_self 2 (by omega)
    have hpow_gt : (x - 1) / U < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hi_lt : i < Nat.log 2 (2 * X) + 1 := by
      have h1 : (x - 1) / U ≤ 2 * X := (Nat.div_le_self _ _).trans (by omega)
      have h2 : i ≤ Nat.log 2 (2 * X) := Nat.log_mono_right h1
      omega
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mp hpow_le
      have hcomm : U * 2 ^ i = 2 ^ i * U := mul_comm _ _
      omega
    · have h1 : (x - 1) / U ≤ 2 ^ (i + 1) - 1 := by omega
      have h2 : x - 1 < U * 2 ^ (i + 1) := by
        have hdm := Nat.div_add_mod (x - 1) U
        have hml := Nat.mod_lt (x - 1) (by omega : 0 < U)
        nlinarith
      have h3 : U * 2 ^ (i + 1) = 2 * (U * 2 ^ i) := by rw [pow_succ]; ring
      omega

private lemma bilinear_box_exponent_le {X M N q : ℕ} (hX : 1024 ≤ X) (hq : 1 ≤ q)
    (hMN : M * N ≤ 2 * X)
    (hM_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (M : ℝ))
    (hN_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ))
    (hq_lb : (X : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ))
    (hq_ub : (q : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ)) :
    (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) ≤
      22 * (X : ℝ) ^ (11 / 6 : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024 : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set L := Real.log (q : ℝ) + 1
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
  have hMNR : (M : ℝ) * (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hMN
  have hM_ub : (M : ℝ) ≤ 4 * (X : ℝ) ^ (5 / 6 : ℝ) := by
    have h1 : (M : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ)) ≤ 2 * (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hN_lb (Nat.cast_nonneg M)).trans hMNR
    have hX56 : (X : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ) = (X : ℝ) ^ (5 / 6 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX_pos]; norm_num
    rw [← hX56, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have hN_ub : (N : ℝ) ≤ 4 * (X : ℝ) ^ (5 / 6 : ℝ) := by
    have h1 : (N : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ)) ≤ 2 * (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_lb (Nat.cast_nonneg N)).trans (by linarith [mul_comm (M : ℝ) (N : ℝ)])
    have hX56 : (X : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ) = (X : ℝ) ^ (5 / 6 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX_pos]; norm_num
    rw [← hX56, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have hX116 : (X : ℝ) * (X : ℝ) ^ (5 / 6 : ℝ) = (X : ℝ) ^ (11 / 6 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hX_pos]; norm_num
  have hX95_le : (X : ℝ) ^ (9 / 5 : ℝ) ≤ (X : ℝ) ^ (11 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have ht1 : (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * (M : ℝ) ≤ 4 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
    have hdiv : (X : ℝ) ^ (2 : ℕ) / (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (9 / 5 : ℝ) := by
      rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
    calc (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * (M : ℝ)
        = ((M : ℝ) * (N : ℝ)) ^ 2 / (q : ℝ) := by ring
      _ ≤ (2 * (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 5 : ℝ) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hMNR 2) (by positivity) hq_lb
      _ = 4 * ((X : ℝ) ^ (2 : ℕ) / (X : ℝ) ^ (1 / 5 : ℝ)) := by ring
      _ = 4 * (X : ℝ) ^ (9 / 5 : ℝ) := by rw [hdiv]
      _ ≤ 4 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
          have h1 : (X : ℝ) ^ (9 / 5 : ℝ) ≤ (X : ℝ) ^ (11 / 6 : ℝ) * L :=
            hX95_le.trans (le_mul_of_one_le_right (by positivity) hL1)
          linarith
  have ht2 : (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * ((q : ℝ) * L) ≤ 8 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
    have hrew2 : (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * ((q : ℝ) * L) =
        ((M : ℝ) * (N : ℝ)) * (N : ℝ) * L := by field_simp [hq_pos.ne']
    rw [hrew2]
    calc ((M : ℝ) * (N : ℝ)) * (N : ℝ) * L
        ≤ (2 * (X : ℝ)) * (4 * (X : ℝ) ^ (5 / 6 : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul hMNR hN_ub (Nat.cast_nonneg N) (by positivity)) (by linarith)
      _ = 8 * ((X : ℝ) * (X : ℝ) ^ (5 / 6 : ℝ)) * L := by ring
      _ = 8 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by rw [hX116]
  have ht3 : (M : ℝ) * (N : ℝ) * (M : ℝ) ≤ 8 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
    calc (M : ℝ) * (N : ℝ) * (M : ℝ)
        ≤ (2 * (X : ℝ)) * (4 * (X : ℝ) ^ (5 / 6 : ℝ)) :=
          mul_le_mul hMNR hM_ub (Nat.cast_nonneg M) (by positivity)
      _ = 8 * ((X : ℝ) * (X : ℝ) ^ (5 / 6 : ℝ)) := by ring
      _ = 8 * (X : ℝ) ^ (11 / 6 : ℝ) := by rw [hX116]
      _ ≤ 8 * (X : ℝ) ^ (11 / 6 : ℝ) * L := le_mul_of_one_le_right (by positivity) hL1
  have ht4 : (M : ℝ) * (N : ℝ) * ((q : ℝ) * L) ≤ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
    have hX95 : (X : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (9 / 5 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (M : ℝ) * (N : ℝ) * ((q : ℝ) * L)
        ≤ (2 * (X : ℝ)) * ((X : ℝ) ^ (4 / 5 : ℝ) * L) :=
          mul_le_mul hMNR (mul_le_mul_of_nonneg_right hq_ub (by linarith)) (by positivity) (by positivity)
      _ = 2 * ((X : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) * L := by ring
      _ = 2 * (X : ℝ) ^ (9 / 5 : ℝ) * L := by rw [hX95]
      _ ≤ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
          have : 0 ≤ 2 * L := by linarith
          nlinarith only [hX95_le, this]
  have hexp : (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * L) =
      (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * (M : ℝ) +
      (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ)) * ((q : ℝ) * L) +
      (M : ℝ) * (N : ℝ) * (M : ℝ) +
      (M : ℝ) * (N : ℝ) * ((q : ℝ) * L) := by ring
  linarith only [hexp, ht1, ht2, ht3, ht4]

private lemma vaughanTypeII_absorb_logs {X q : ℕ} {C_div : ℝ}
    (hX : 1024 ≤ X) (hq : 1 ≤ q) (hq_ub : (q : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ))
    (hC_div_pos : 0 < C_div) :
    ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ 2 *
      (40 * (C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ)) *
        (C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) *
        (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1)) ≤
      10 ^ 16 * (C_div ^ 3 + 1) * (X : ℝ) ^ (49 / 50 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024 : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * X)
  have h2X_ge1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  set K_dy : ℕ := Nat.log 2 (2 * X) + 1
  set B_u : ℝ := C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ)
  set B_v : ℝ := C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)
  have hlog2X_le : Real.log ((2 * X : ℕ) : ℝ) ≤ 400 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have h2X_le : ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [this]; nlinarith only [hX1024]
    calc Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) := Real.log_le_log h2X_pos h2X_le
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (200 * (X : ℝ) ^ (1 / 200 : ℝ)) := mul_le_mul_of_nonneg_left (log_le_200_rpow hX_pos) (by norm_num)
      _ = 400 * (X : ℝ) ^ (1 / 200 : ℝ) := by ring
  have hKdy_le : (K_dy : ℝ) ≤ 801 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 := natLog2_le_two_log (n := 2 * X) (by omega)
    have hX200 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    dsimp only [K_dy]; push_cast; linarith only [h1, hlog2X_le, hX200]
  have hsqrtLq_le : Real.sqrt (Real.log (q : ℝ) + 1) ≤ 201 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have hq_leX : (q : ℝ) ≤ (X : ℝ) :=
      hq_ub.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have hLq : Real.log (q : ℝ) + 1 ≤ 201 * (X : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hq_pos hq_leX
      have h2 := log_le_200_rpow hX_pos
      have hX200 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith only [h1, h2, hX200]
    have hsq : Real.sqrt (Real.log (q : ℝ) + 1) ≤ Real.log (q : ℝ) + 1 := by
      have hge1 : (1 : ℝ) ≤ Real.log (q : ℝ) + 1 := by linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [hge1]
    linarith only [hsq, hLq]
  have h2X_5200 : ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ) * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) ≤
      2 * (X : ℝ) ^ (5 / 200 : ℝ) := by
    rw [← Real.rpow_add h2X_pos]
    have h2X_eq : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    rw [show (3 / 200 : ℝ) + 1 / 100 = 5 / 200 by norm_num, h2X_eq, Real.mul_rpow (by norm_num) hX_pos.le]
    have h2_le : (2 : ℝ) ^ (5 / 200 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (5 / 200 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hBuBv : B_u * B_v ≤ 800 * C_div ^ 3 * (X : ℝ) ^ (6 / 200 : ℝ) := by
    dsimp only [B_u, B_v]
    have hexp : (X : ℝ) ^ (5 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) = (X : ℝ) ^ (6 / 200 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ)) *
            (C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ))
        = C_div ^ 3 * (((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ) * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ)) *
            Real.log ((2 * X : ℕ) : ℝ) := by ring
      _ ≤ C_div ^ 3 * (2 * (X : ℝ) ^ (5 / 200 : ℝ)) * (400 * (X : ℝ) ^ (1 / 200 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2X_5200 (by positivity)) hlog2X_le
            (Real.log_nonneg h2X_ge1) (by positivity)
      _ = 800 * C_div ^ 3 * ((X : ℝ) ^ (5 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = 800 * C_div ^ 3 * (X : ℝ) ^ (6 / 200 : ℝ) := by rw [hexp]
  have hpow_comb : ((X : ℝ) ^ (1 / 200 : ℝ)) ^ 2 * (X : ℝ) ^ (6 / 200 : ℝ) *
      (X : ℝ) ^ (11 / 12 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by
    rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hKdy_sq : (K_dy : ℝ) ^ 2 ≤ 801 ^ 2 * ((X : ℝ) ^ (1 / 200 : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg K_dy) hKdy_le 2
    linarith [show (801 * (X : ℝ) ^ (1 / 200 : ℝ)) ^ 2 = 801 ^ 2 * ((X : ℝ) ^ (1 / 200 : ℝ)) ^ 2 by ring]
  calc (K_dy : ℝ) ^ 2 * (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1))
      = (K_dy : ℝ) ^ 2 * (40 * (B_u * B_v) * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1)) := by ring
    _ ≤ (801 ^ 2 * ((X : ℝ) ^ (1 / 200 : ℝ)) ^ 2) *
          (40 * (800 * C_div ^ 3 * (X : ℝ) ^ (6 / 200 : ℝ)) * (X : ℝ) ^ (11 / 12 : ℝ) *
            (201 * (X : ℝ) ^ (1 / 200 : ℝ))) := by
        refine mul_le_mul hKdy_sq ?_ (by positivity) (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBuBv (by norm_num)) (by positivity))
          hsqrtLq_le (Real.sqrt_nonneg _) (by positivity)
    _ = (801 ^ 2 * 40 * 800 * 201) * C_div ^ 3 *
          (((X : ℝ) ^ (1 / 200 : ℝ)) ^ 2 * (X : ℝ) ^ (6 / 200 : ℝ) *
            (X : ℝ) ^ (11 / 12 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
    _ ≤ (801 ^ 2 * 40 * 800 * 201) * C_div ^ 3 * (X : ℝ) ^ (49 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    _ ≤ 10 ^ 16 * (C_div ^ 3 + 1) * (X : ℝ) ^ (49 / 50 : ℝ) := by
        have hnn : 0 ≤ C_div ^ 3 := by positivity
        have h1 : (801 ^ 2 * 40 * 800 * 201 : ℝ) * C_div ^ 3 ≤ 10 ^ 16 * (C_div ^ 3 + 1) := by
          nlinarith only [hnn]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Full Vaughan Type II Bound** on large-`q` minor arcs (`X^(1/5) ≤ q ≤ X^(4/5)`), uniform in `k`. -/
theorem vaughanTypeIISum_bound :
    ∃ C_II : ℝ, 0 < C_II ∧ ∃ X_II : ℕ, 64 ≤ X_II ∧
      ∀ (X : ℕ), X_II ≤ X →
      ∀ (k : ℕ) (α : ℝ) (q : ℕ) (a : ℤ),
        1 ≤ q →
        Real.rpow (X : ℝ) (1 / 5 : ℝ) ≤ (q : ℝ) →
        (q : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) →
        Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2) →
        ‖vaughanTypeIISum ⌊Real.rpow (X : ℝ) (1 / 6 : ℝ)⌋₊ ⌊Real.rpow (X : ℝ) (1 / 6 : ℝ)⌋₊ X k α‖ ≤
          C_II * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := exists_gTau_rpow_bound
  refine ⟨10 ^ 16 * (C_div ^ 3 + 1), by positivity, 1024, by norm_num,
    fun X hX k α q a hq hq_lb hq_ub hcop happrox => ?_⟩
  have hrpow_eq : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
  simp_rw [hrpow_eq] at hq_lb hq_ub ⊢
  set U : ℕ := ⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024 : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX16_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (X : ℝ) := by norm_num; linarith
    have h1 := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h2 : ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num),
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have hU_ge2 : 2 ≤ U := Nat.le_floor hX16_ge2
  have hU_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (U : ℝ) := by
    have hfl : (X : ℝ) ^ (1 / 6 : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Express as norm bilinear sum and partition `u ∈ Ioc U (2X)` and `v ∈ Ioc U (2X)` into dyadic blocks
  rw [vaughanTypeIISum_eq_norm_bilinear]
  let u_coeff : ℕ → ℂ := fun u =>
    ∑ m ∈ (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u),
      ((vaughanA U m : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) m
  let v_coeff : ℕ → ℂ := fun v =>
    ∑ n ∈ (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v),
      ((gLambda n : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) n
  let u_c : ℕ → ℂ := fun u => if U < u then u_coeff u else 0
  let v_c : ℕ → ℂ := fun v => if U < v then v_coeff v else 0
  -- Pointwise bounds on `u_c` and `v_c`
  have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * X)
  have h2X_ge1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hu_bd : ∀ u : ℕ, u ≤ 2 * X →
      ‖u_c u‖ ≤ C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ) := by
    intro u hu
    dsimp only [u_c]
    split_ifs with hUu
    · have hu1 : 1 ≤ u := by omega
      have hcard : ((gPrimaryBall (2 * X)).filter (fun m => gnorm m = u)).card ≤ GaussianNormMinor.gRepCount u := by
        unfold GaussianNormMinor.gRepCount
        refine Finset.card_le_card fun m hm => ?_
        simp only [Finset.mem_filter, mem_gPrimaryBall] at hm ⊢
        exact ⟨⟨hm.1.1, hm.2.le⟩, hm.2⟩
      have hrep : (GaussianNormMinor.gRepCount u : ℝ) ≤ C_div * (u : ℝ) ^ (1 / 100 : ℝ) :=
        gRepCount_le_of_bound hC_div hu1
      have hterm : ∀ m ∈ (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u),
          ‖((vaughanA U m : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) m‖ ≤ C_div * (u : ℝ) ^ (1 / 200 : ℝ) := by
        intro m hm
        have hm_p := (mem_gPrimaryBall.mp (Finset.mem_filter.mp hm).1).1
        have hm_gn := (Finset.mem_filter.mp hm).2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |vaughanA U m| * ‖gAngChar (2 * (k : ℤ)) m‖
            ≤ |vaughanA U m| * 1 := mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (abs_nonneg _)
          _ = |vaughanA U m| := mul_one _
          _ ≤ (gTau m : ℝ) := abs_vaughanA_le U m
          _ ≤ C_div * (gnorm m : ℝ) ^ (1 / 200 : ℝ) := hC_div m (isPrimary_ne_zero hm_p)
          _ = C_div * (u : ℝ) ^ (1 / 200 : ℝ) := by rw [hm_gn]
      calc ‖u_coeff u‖ ≤ ∑ m ∈ (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u),
              ‖((vaughanA U m : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ (gPrimaryBall (2 * X)).filter (fun m => gnorm m = u),
              (C_div * (u : ℝ) ^ (1 / 200 : ℝ)) := Finset.sum_le_sum hterm
        _ = (((gPrimaryBall (2 * X)).filter (fun m => gnorm m = u)).card : ℝ) *
              (C_div * (u : ℝ) ^ (1 / 200 : ℝ)) := by simp
        _ ≤ (C_div * (u : ℝ) ^ (1 / 100 : ℝ)) * (C_div * (u : ℝ) ^ (1 / 200 : ℝ)) :=
            mul_le_mul ((by exact_mod_cast hcard : _ ≤ (GaussianNormMinor.gRepCount u : ℝ)).trans hrep)
              le_rfl (by positivity) (by positivity)
        _ = C_div ^ 2 * ((u : ℝ) ^ (1 / 100 : ℝ) * (u : ℝ) ^ (1 / 200 : ℝ)) := by ring
        _ = C_div ^ 2 * (u : ℝ) ^ (3 / 200 : ℝ) := by
            rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < u))]; norm_num
        _ ≤ C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg u) (by exact_mod_cast hu) (by norm_num)) (sq_nonneg _)
    · rw [norm_zero]; positivity
  have hv_bd : ∀ v : ℕ, v ≤ 2 * X →
      ‖v_c v‖ ≤ C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    intro v hv
    dsimp only [v_c]
    split_ifs with hUv
    · have hv1 : 1 ≤ v := by omega
      have hcard : ((gPrimaryBall (2 * X)).filter (fun n => gnorm n = v)).card ≤ GaussianNormMinor.gRepCount v := by
        unfold GaussianNormMinor.gRepCount
        refine Finset.card_le_card fun n hn => ?_
        simp only [Finset.mem_filter, mem_gPrimaryBall] at hn ⊢
        exact ⟨⟨hn.1.1, hn.2.le⟩, hn.2⟩
      have hrep : (GaussianNormMinor.gRepCount v : ℝ) ≤ C_div * (v : ℝ) ^ (1 / 100 : ℝ) :=
        gRepCount_le_of_bound hC_div hv1
      have hterm : ∀ n ∈ (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v),
          ‖((gLambda n : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) n‖ ≤ Real.log ((2 * X : ℕ) : ℝ) := by
        intro n hn
        have hn_p := (mem_gPrimaryBall.mp (Finset.mem_filter.mp hn).1).1
        have hn_gn := (Finset.mem_filter.mp hn).2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg n)]
        calc gLambda n * ‖gAngChar (2 * (k : ℤ)) n‖
            ≤ gLambda n * 1 := mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (gLambda_nonneg n)
          _ = gLambda n := mul_one _
          _ ≤ Real.log (gnorm n : ℝ) := gLambda_le_log_gnorm (isPrimary_ne_zero hn_p)
          _ ≤ Real.log ((2 * X : ℕ) : ℝ) :=
              Real.log_le_log (by rw [hn_gn]; exact_mod_cast (by omega : 0 < v)) (by rw [hn_gn]; exact_mod_cast hv)
      calc ‖v_coeff v‖ ≤ ∑ n ∈ (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v),
              ‖((gLambda n : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ (gPrimaryBall (2 * X)).filter (fun n => gnorm n = v),
              Real.log ((2 * X : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = (((gPrimaryBall (2 * X)).filter (fun n => gnorm n = v)).card : ℝ) *
              Real.log ((2 * X : ℕ) : ℝ) := by simp
        _ ≤ (C_div * (v : ℝ) ^ (1 / 100 : ℝ)) * Real.log ((2 * X : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((by exact_mod_cast hcard : _ ≤ (GaussianNormMinor.gRepCount v : ℝ)).trans hrep)
              (Real.log_nonneg h2X_ge1)
        _ ≤ C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv) (by norm_num)) hC_div_pos.le)
              (Real.log_nonneg h2X_ge1)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (Real.log_nonneg h2X_ge1)
  -- Dyadic partition of `Ioc U (2 * X)` into disjoint `Ioc (U * 2^i) (2 * (U * 2^i))`
  let K_dy : ℕ := Nat.log 2 (2 * X) + 1
  obtain ⟨hdy_disj, hdy_cover⟩ := dyadic_Ioc_cover_disj (X := X) (by omega : 1 ≤ U)
  -- Extend sum to full dyadic union (terms with `u > 2 * X` or `v > 2 * X` cannot satisfy `u * v ≤ 2 * X`!)
  let D_all := (Finset.range K_dy).biUnion (fun i => Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)))
  have hsum_dyadic : (∑ u ∈ Finset.Ioc U (2 * X), u_coeff u *
        ∑ v ∈ (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X), v_coeff v * phase α (u * v)) =
      ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy,
        ∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), u_c u *
          ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
            v_c v * phase α (u * v) := by
    have hsub1 : Finset.Ioc U (2 * X) ⊆ D_all := fun x hx => hdy_cover x hx
    have hinner_ext : ∀ u ∈ Finset.Ioc U (2 * X),
        (∑ v ∈ (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X), v_coeff v * phase α (u * v)) =
        ∑ v ∈ D_all.filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v) := by
      intro u hu
      have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
      have hfilt_sub : (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X) ⊆
          D_all.filter (fun v => u * v ≤ 2 * X) := Finset.filter_subset_filter _ hsub1
      have hfilt_eq : (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X) =
          D_all.filter (fun v => u * v ≤ 2 * X) := by
        refine Finset.Subset.antisymm hfilt_sub fun v hv => ?_
        rcases Finset.mem_filter.mp hv with ⟨hvd, huv⟩
        rcases Finset.mem_biUnion.mp hvd with ⟨j, _, hvj⟩
        have hUv : U < v := by
          have := (Finset.mem_Ioc.mp hvj).1
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          nlinarith
        have hv2X : v ≤ 2 * X := by nlinarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hUv, hv2X⟩, huv⟩
      rw [← hfilt_eq]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hUv : U < v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).1
      simp [v_c, hUv]
    have houter_eq : (∑ u ∈ Finset.Ioc U (2 * X), u_coeff u *
          ∑ v ∈ (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X), v_coeff v * phase α (u * v)) =
        ∑ u ∈ D_all, u_c u * ∑ v ∈ D_all.filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v) := by
      have hstep : (∑ u ∈ Finset.Ioc U (2 * X), u_coeff u *
            ∑ v ∈ (Finset.Ioc U (2 * X)).filter (fun v => u * v ≤ 2 * X), v_coeff v * phase α (u * v)) =
          ∑ u ∈ Finset.Ioc U (2 * X), u_c u *
            ∑ v ∈ D_all.filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hinner_ext u hu]
        simp [u_c, (Finset.mem_Ioc.mp hu).1]
      rw [hstep]
      refine Finset.sum_subset hsub1 fun u hud hnot => ?_
      rcases Finset.mem_biUnion.mp hud with ⟨i, _, hui⟩
      have hUu : U < u := by
        have := (Finset.mem_Ioc.mp hui).1
        have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
        nlinarith
      have hu_gt : 2 * X < u := by
        by_contra hle; exact hnot (Finset.mem_Ioc.mpr ⟨hUu, by omega⟩)
      have hempty : D_all.filter (fun v => u * v ≤ 2 * X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hvd huv
        rcases Finset.mem_biUnion.mp hvd with ⟨j, _, hvj⟩
        have h1 : 1 ≤ v := by
          have := (Finset.mem_Ioc.mp hvj).1
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          nlinarith
        nlinarith
      rw [hempty, Finset.sum_empty, mul_zero]
    rw [houter_eq, Finset.sum_biUnion hdy_disj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner_split : ∀ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)),
        (∑ v ∈ D_all.filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v)) =
        ∑ j ∈ Finset.range K_dy,
          ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
            v_c v * phase α (u * v) := by
      intro u _
      rw [Finset.sum_filter, Finset.sum_biUnion hdy_disj]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    have hstep_i : (∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)),
          u_c u * ∑ v ∈ D_all.filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v)) =
        ∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)),
          ∑ j ∈ Finset.range K_dy, u_c u *
            ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
              v_c v * phase α (u * v) :=
      Finset.sum_congr rfl fun u hu => by rw [hinner_split u hu, Finset.mul_sum]
    rw [hstep_i, Finset.sum_comm]
  rw [hsum_dyadic]
  -- Bound each dyadic box `(i, j)`
  set B_u : ℝ := C_div ^ 2 * ((2 * X : ℕ) : ℝ) ^ (3 / 200 : ℝ)
  set B_v : ℝ := C_div * ((2 * X : ℕ) : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)
  have hBu_nn : 0 ≤ B_u := by dsimp only [B_u]; positivity
  have hBv_nn : 0 ≤ B_v := by dsimp only [B_v]; exact mul_nonneg (by positivity) (Real.log_nonneg h2X_ge1)
  have hbox_bd : ∀ i ∈ Finset.range K_dy, ∀ j ∈ Finset.range K_dy,
      ‖∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), u_c u *
          ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
            v_c v * phase α (u * v)‖ ≤
        40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1) := by
    intro i _ j _
    set M := U * 2 ^ i
    set N := U * 2 ^ j
    by_cases hMN : 2 * X < M * N
    · -- Empty sum since `u > M` and `v > N` implies `u * v > M * N > 2 * X`
      have hzero : (∑ u ∈ Finset.Ioc M (2 * M), u_c u *
          ∑ v ∈ (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v)) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hempty : (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv huv
          have h1 := (Finset.mem_Ioc.mp hu).1
          have h2 := (Finset.mem_Ioc.mp hv).1
          nlinarith
        rw [hempty, Finset.sum_empty, mul_zero]
      rw [hzero, norm_zero]
      have : 0 ≤ Real.log (q : ℝ) + 1 := by linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
      positivity
    · have hMN_le : M * N ≤ 2 * X := by omega
      have hM_geU : U ≤ M := Nat.le_mul_of_pos_right U (Nat.one_le_pow i 2 (by norm_num))
      have hN_geU : U ≤ N := Nat.le_mul_of_pos_right U (Nat.one_le_pow j 2 (by norm_num))
      have hM1 : 1 ≤ M := by omega
      have hN1 : 1 ≤ N := by omega
      -- On non-empty box, any `u ∈ Ioc M (2M)` has `u ≤ 2 * X`? Wait: only `u ≤ 2 * X / N ≤ 2 * X` participates!
      -- Replace `u_c` by `u_c'` zeroed outside `≤ 2 * X` (same value on sum since `v ≥ 1 → u ≤ 2X`)
      let u_c' : ℕ → ℂ := fun u => if u ≤ 2 * X then u_c u else 0
      let v_c' : ℕ → ℂ := fun v => if v ≤ 2 * X then v_c v else 0
      have hrew : (∑ u ∈ Finset.Ioc M (2 * M), u_c u *
            ∑ v ∈ (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X), v_c v * phase α (u * v)) =
          ∑ u ∈ Finset.Ioc M (2 * M), u_c' u *
            ∑ v ∈ (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X), v_c' v * phase α (u * v) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases hu2X : u ≤ 2 * X
        · simp only [u_c', ite_eq_left hu2X]
          congr 1
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv2X : v ≤ 2 * X := by
            have huv := (Finset.mem_filter.mp hv).2
            have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
            nlinarith
          simp [v_c', hv2X]
        · have hempty : (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v hv huv
            have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
            nlinarith
          rw [hempty, Finset.sum_empty, mul_zero, Finset.sum_empty, mul_zero]
      rw [hrew]
      have hsq := norm_bilinear_phase_sum_le (X := X) hM1 hN1 hq hcop happrox u_c' v_c' hBu_nn hBv_nn
        (fun u _ => by dsimp only [u_c']; split_ifs with h; exact hu_bd u h; rw [norm_zero]; exact hBu_nn)
        (fun v _ => by dsimp only [v_c']; split_ifs with h; exact hv_bd v h; rw [norm_zero]; exact hBv_nn)
      -- Bound `M * N * (N / q + 1) * (M + q * (log q + 1)) ≤ 22 * X^(11/6) * (log q + 1)`
      set L := Real.log (q : ℝ) + 1
      have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
      have hprod_le : (M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * L) ≤
          22 * (X : ℝ) ^ (11 / 6 : ℝ) * L :=
        bilinear_box_exponent_le hX hq hMN_le
          (hU_lb.trans (by exact_mod_cast hM_geU))
          (hU_lb.trans (by exact_mod_cast hN_geU))
          hq_lb hq_ub
      have hsq_final : ‖∑ u ∈ Finset.Ioc M (2 * M), u_c' u *
            ∑ v ∈ (Finset.Ioc N (2 * N)).filter (fun v => u * v ≤ 2 * X), v_c' v * phase α (u * v)‖ ^ 2 ≤
          (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt L) ^ 2 := by
        have hrhs_sq : (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt L) ^ 2 =
            1600 * B_u ^ 2 * B_v ^ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
          have hXsq : ((X : ℝ) ^ (11 / 12 : ℝ)) ^ 2 = (X : ℝ) ^ (11 / 6 : ℝ) := by
            rw [sq, ← Real.rpow_add hX_pos]; norm_num
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hXsq, Real.sq_sqrt (by linarith)]
          ring
        rw [hrhs_sq]
        have hstep1 : 33 * B_u ^ 2 * B_v ^ 2 * (M : ℝ) * (N : ℝ) *
            ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * L) =
            (33 * B_u ^ 2 * B_v ^ 2) * ((M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * L)) := by ring
        calc ‖_‖ ^ 2 ≤ (33 * B_u ^ 2 * B_v ^ 2) *
                ((M : ℝ) * (N : ℝ) * ((N : ℝ) / (q : ℝ) + 1) * ((M : ℝ) + (q : ℝ) * L)) := by
              rw [← hstep1]; exact hsq
          _ ≤ (33 * B_u ^ 2 * B_v ^ 2) * (22 * (X : ℝ) ^ (11 / 6 : ℝ) * L) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ ≤ 1600 * B_u ^ 2 * B_v ^ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by
              have hnn : 0 ≤ B_u ^ 2 * B_v ^ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * L := by positivity
              nlinarith only [hnn]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_final
  -- Sum over `(K_dy)^2` dyadic boxes and absorb logs into `X ^ (49 / 50)`
  have hsum_all : ‖∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy,
        ∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), u_c u *
          ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
            v_c v * phase α (u * v)‖ ≤
      (K_dy : ℝ) ^ 2 * (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1)) := by
    calc ‖_‖ ≤ ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy,
            ‖∑ u ∈ Finset.Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), u_c u *
              ∑ v ∈ (Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))).filter (fun v => u * v ≤ 2 * X),
                v_c v * phase α (u * v)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _i ∈ Finset.range K_dy, ∑ _j ∈ Finset.range K_dy,
            (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox_bd i hi j hj
      _ = (K_dy : ℝ) ^ 2 * (40 * B_u * B_v * (X : ℝ) ^ (11 / 12 : ℝ) * Real.sqrt (Real.log (q : ℝ) + 1)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact hsum_all.trans (vaughanTypeII_absorb_logs hX hq hq_ub hC_div_pos)

end

end GaussianNormMinor
