import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

section Helpers

open scoped Classical

private noncomputable def psi (t : ℝ) : ℝ :=
  2 * t - ((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t))

private lemma psi_neg (t : ℝ) : psi (-t) = -psi t := by
  unfold psi
  ring_nf

private lemma log_one_sub_ge (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    -s - s ^ 2 ≤ Real.log (1 - s) := by
  let g : ℝ → ℝ := fun u => Real.log (1 - u) + u + u ^ 2
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (-(1 - u)⁻¹ + 1 + 2 * u) u := by
    intro u hu
    have hpos : (1 - u : ℝ) ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - u)) u :=
      h1.log hpos
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h4 := (h2.add (hasDerivAt_id u)).add h3
    convert h4 using 1
    · funext x; simp [g]
    · ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hmem := interior_subset hu
      rw [(hderiv u hmem).deriv]
      have hpos : 0 < 1 - u := by linarith [hmem.2]
      have hnonneg : 0 ≤ u * (1 - 2 * u) / (1 - u) :=
        div_nonneg (mul_nonneg hmem.1 (by linarith [hmem.2])) hpos.le
      have heq : -(1 - u)⁻¹ + 1 + 2 * u = u * (1 - 2 * u) / (1 - u) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      exact hnonneg
  have h0 : g 0 ≤ g s := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
  simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h0
  linarith

private lemma hasDerivAt_psi (t : ℝ) (ht : |t| < 1) :
    HasDerivAt psi (-Real.log (1 - t ^ 2)) t := by
  have hlt : -1 < t ∧ t < 1 := abs_lt.mp ht
  have hp : (0 : ℝ) < 1 + t := by linarith
  have hm : (0 : ℝ) < 1 - t := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  have h3 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
    h1.mul (h1.log hp.ne')
  have h4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t :=
    h2.mul (h2.log hm.ne')
  have h5 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h6 := h5.sub (h3.sub h4)
  convert h6 using 1
  · funext x; simp [psi]
  · have hlog : Real.log (1 - t ^ 2) = Real.log (1 + t) + Real.log (1 - t) := by
      have : (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) := by ring
      rw [this, Real.log_mul hp.ne' hm.ne']
    rw [hlog]
    field_simp [hp.ne', hm.ne']
    ring

private lemma psi_bounds_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ psi t - t ^ 3 / 3 ∧ psi t - t ^ 3 / 3 ≤ t ^ 5 := by
  have habs : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), |u| < 1 := by
    intro u hu
    rw [abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  constructor
  · let f1 : ℝ → ℝ := fun u => psi u - u ^ 3 / 3
    have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt f1 (-Real.log (1 - u ^ 2) - u ^ 2) u := by
      intro u hu
      have hp : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1
        ring
      exact (hasDerivAt_psi u (habs u hu)).sub hp
    have hm1 : MonotoneOn f1 (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      · exact fun u hu => (hd1 u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hmem := interior_subset hu
        rw [(hd1 u hmem).deriv]
        have hpos : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, hmem.2]
        have hle : Real.log (1 - u ^ 2) ≤ (1 - u ^ 2) - 1 := Real.log_le_sub_one_of_pos hpos
        linarith
    have h0 : f1 0 ≤ f1 t := hm1 ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    have hf0 : f1 0 = 0 := by simp [f1, psi]
    simp only [f1, hf0] at h0
    linarith
  · let f2 : ℝ → ℝ := fun u => u ^ 5 - (psi u - u ^ 3 / 3)
    have hd2 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt f2 (5 * u ^ 4 + Real.log (1 - u ^ 2) + u ^ 2) u := by
      intro u hu
      have hp5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
        simpa using hasDerivAt_pow 5 u
      have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1
        ring
      convert hp5.sub ((hasDerivAt_psi u (habs u hu)).sub hp3) using 1
      ring
    have hm2 : MonotoneOn f2 (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      · exact fun u hu => (hd2 u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd2 u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hmem := interior_subset hu
        rw [(hd2 u hmem).deriv]
        have hge := log_one_sub_ge (u ^ 2) (sq_nonneg u) (by nlinarith [hmem.1, hmem.2])
        have h4 : 0 ≤ u ^ 4 := by positivity
        nlinarith
    have h0 : f2 0 ≤ f2 t := hm2 ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    have hf0 : f2 0 = 0 := by simp [f2, psi]
    simp only [f2, hf0] at h0
    linarith

private lemma abs_psi_sub_cubic_le (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |psi t - t ^ 3 / 3| ≤ |t| ^ 5 := by
  by_cases h : 0 ≤ t
  · have ⟨hlo, hhi⟩ := psi_bounds_nonneg t h (abs_le.mp ht).2
    rw [abs_of_nonneg hlo, abs_of_nonneg h]
    exact hhi
  · have ⟨hlo, hhi⟩ := psi_bounds_nonneg (-t) (by linarith) (by linarith [(abs_le.mp ht).1])
    have heq : psi (-t) - (-t) ^ 3 / 3 = -(psi t - t ^ 3 / 3) := by rw [psi_neg]; ring
    rw [heq] at hlo hhi
    rw [abs_of_nonpos (by linarith), abs_of_neg (lt_of_not_ge h)]
    exact hhi

private lemma cell_diff_approx (M D d : ℝ) (hM : 0 ≤ M) (hD : |D| ≤ M)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    |((M + d * D) * Real.log (M + d * D) - (M - d * D) * Real.log (M - d * D)) -
      (2 * d * D * Real.log M + 2 * d * D - if M = 0 then 0 else d ^ 3 / 3 * (D ^ 3 / M ^ 2))| ≤
      M * d ^ 5 := by
  by_cases hM0 : M = 0
  · subst hM0
    have hD0 : D = 0 := abs_nonpos_iff.mp hD
    subst hD0
    simp
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    set z : ℝ := D / M
    have hz : |z| ≤ 1 := by
      rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
      exact hD
    have hdz : |d * z| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hd0]
      nlinarith
    have hp : 0 < 1 + d * z := by linarith [(abs_le.mp hdz).1]
    have hm : 0 < 1 - d * z := by linarith [(abs_le.mp hdz).2]
    have hMp : M + d * D = M * (1 + d * z) := by
      simp only [z]
      field_simp [hMpos.ne']
    have hMm : M - d * D = M * (1 - d * z) := by
      simp only [z]
      field_simp [hMpos.ne']
    have hlogp : Real.log (M + d * D) = Real.log M + Real.log (1 + d * z) := by
      rw [hMp, Real.log_mul hMpos.ne' hp.ne']
    have hlogm : Real.log (M - d * D) = Real.log M + Real.log (1 - d * z) := by
      rw [hMm, Real.log_mul hMpos.ne' hm.ne']
    have hDeq : D = M * z := by
      simp only [z]
      field_simp [hMpos.ne']
    have heq : ((M + d * D) * Real.log (M + d * D) - (M - d * D) * Real.log (M - d * D)) -
        (2 * d * D * Real.log M + 2 * d * D - d ^ 3 / 3 * (D ^ 3 / M ^ 2)) =
        -M * (psi (d * z) - (d * z) ^ 3 / 3) := by
      rw [hlogp, hlogm, hDeq]
      unfold psi
      field_simp [hMpos.ne']
      ring
    simp only [hM0, ↓reduceIte]
    rw [heq, abs_mul, abs_neg, abs_of_pos hMpos]
    have hbd := abs_psi_sub_cubic_le (d * z) hdz
    have hpow : |d * z| ^ 5 ≤ d ^ 5 := by
      have : |d * z| ≤ d := by
        rw [abs_mul, abs_of_pos hd0]
        nlinarith
      exact pow_le_pow_left₀ (abs_nonneg _) this 5
    exact mul_le_mul_of_nonneg_left (le_trans hbd hpow) hMpos.le

private lemma abs_sum_cubic_le {m : ℕ} (u a : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hus : ∑ i, u i = 1)
    (ha : ∀ i, |a i| ≤ u i) (has : ∑ i, a i = 0) :
    |∑ i, if u i = 0 then (0 : ℝ) else (a i) ^ 3 / (u i) ^ 2| ≤ 1 / 4 := by
  have hlo : ∀ i : Fin m,
      (3 / 4 : ℝ) * a i - (1 / 4 : ℝ) * u i ≤
        if u i = 0 then (0 : ℝ) else (a i) ^ 3 / (u i) ^ 2 := by
    intro i
    by_cases h0 : u i = 0
    · have ha0 : a i = 0 := abs_nonpos_iff.mp (h0 ▸ ha i)
      simp [h0, ha0]
    · have hpos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm h0)
      have ⟨h1, _⟩ := abs_le.mp (ha i)
      simp only [h0, ↓reduceIte]
      have hfac : (a i) ^ 3 / (u i) ^ 2 - ((3 / 4 : ℝ) * a i - (1 / 4 : ℝ) * u i) =
          (u i + a i) * (a i - u i / 2) ^ 2 / (u i) ^ 2 := by
        field_simp [hpos.ne']
        ring
      have hnn : 0 ≤ (u i + a i) * (a i - u i / 2) ^ 2 / (u i) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      linarith
  have hhi : ∀ i : Fin m,
      (if u i = 0 then (0 : ℝ) else (a i) ^ 3 / (u i) ^ 2) ≤
        (3 / 4 : ℝ) * a i + (1 / 4 : ℝ) * u i := by
    intro i
    by_cases h0 : u i = 0
    · have ha0 : a i = 0 := abs_nonpos_iff.mp (h0 ▸ ha i)
      simp [h0, ha0]
    · have hpos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm h0)
      have ⟨_, h2⟩ := abs_le.mp (ha i)
      simp only [h0, ↓reduceIte]
      have hfac : ((3 / 4 : ℝ) * a i + (1 / 4 : ℝ) * u i) - (a i) ^ 3 / (u i) ^ 2 =
          (u i - a i) * (a i + u i / 2) ^ 2 / (u i) ^ 2 := by
        field_simp [hpos.ne']
        ring
      have hnn : 0 ≤ (u i - a i) * (a i + u i / 2) ^ 2 / (u i) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      linarith
  rw [abs_le]
  constructor
  · calc (-(1 / 4) : ℝ)
        = (3 / 4 : ℝ) * (∑ i, a i) - (1 / 4 : ℝ) * (∑ i, u i) := by rw [has, hus]; ring
      _ = ∑ i, ((3 / 4 : ℝ) * a i - (1 / 4 : ℝ) * u i) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ i, if u i = 0 then (0 : ℝ) else (a i) ^ 3 / (u i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hlo i
  · calc ∑ i, (if u i = 0 then (0 : ℝ) else (a i) ^ 3 / (u i) ^ 2)
        ≤ ∑ i, ((3 / 4 : ℝ) * a i + (1 / 4 : ℝ) * u i) :=
            Finset.sum_le_sum fun i _ => hhi i
      _ = (3 / 4 : ℝ) * (∑ i, a i) + (1 / 4 : ℝ) * (∑ i, u i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 / 4 := by rw [has, hus]; ring

private lemma abs_cubic_perturb (m0 d0 m1 d1 : ℝ)
    (hm0 : 0 ≤ m0) (hd0 : |d0| ≤ m0) (hm1 : 0 ≤ m1) (hd1 : |d1| ≤ m1) :
    |(if m0 + m1 = 0 then (0 : ℝ) else (d0 + d1) ^ 3 / (m0 + m1) ^ 2) -
      (if m0 = 0 then (0 : ℝ) else d0 ^ 3 / m0 ^ 2)| ≤ 7 * m1 := by
  by_cases h0 : m0 = 0
  · subst h0
    have hd0z : d0 = 0 := abs_nonpos_iff.mp hd0
    subst hd0z
    simp only [zero_add, ↓reduceIte, sub_zero]
    by_cases h1 : m1 = 0
    · simp [h1]
    · have hm1p : 0 < m1 := lt_of_le_of_ne hm1 (Ne.symm h1)
      simp only [h1, ↓reduceIte]
      have hz : |d1| / m1 ≤ 1 := (div_le_one hm1p).mpr hd1
      rw [abs_div, abs_pow, abs_of_pos (sq_pos_of_pos hm1p)]
      calc |d1| ^ 3 / m1 ^ 2
          = m1 * (|d1| / m1) ^ 3 := by field_simp [hm1p.ne']
        _ ≤ m1 * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 3) hm1p.le
        _ ≤ 7 * m1 := by linarith
  · have hm0p : 0 < m0 := lt_of_le_of_ne hm0 (Ne.symm h0)
    have hMp : 0 < m0 + m1 := by linarith
    simp only [hMp.ne', h0, ↓reduceIte]
    set z : ℝ := (d0 + d1) / (m0 + m1)
    set z0 : ℝ := d0 / m0
    have hz : |z| ≤ 1 := by
      rw [abs_div, abs_of_pos hMp, div_le_one hMp]
      exact le_trans (abs_add_le d0 d1) (by linarith)
    have hz0 : |z0| ≤ 1 := by
      rw [abs_div, abs_of_pos hm0p, div_le_one hm0p]
      exact hd0
    have hdiff : |z - z0| ≤ 2 * m1 / (m0 + m1) := by
      have heq : z - z0 = (d1 * m0 - d0 * m1) / ((m0 + m1) * m0) := by
        simp only [z, z0]
        field_simp [hMp.ne', hm0p.ne']
        ring
      rw [heq, abs_div, abs_of_pos (mul_pos hMp hm0p)]
      have hnum : |d1 * m0 - d0 * m1| ≤ 2 * m1 * m0 := by
        calc |d1 * m0 - d0 * m1|
            ≤ |d1 * m0| + |d0 * m1| := abs_sub _ _
          _ = |d1| * m0 + |d0| * m1 := by
                rw [abs_mul, abs_mul, abs_of_pos hm0p, abs_of_nonneg hm1]
          _ ≤ m1 * m0 + m0 * m1 := by
                have h1 := mul_le_mul_of_nonneg_right hd1 hm0p.le
                have h2 := mul_le_mul_of_nonneg_right hd0 hm1
                linarith
          _ = 2 * m1 * m0 := by ring
      calc |d1 * m0 - d0 * m1| / ((m0 + m1) * m0)
          ≤ 2 * m1 * m0 / ((m0 + m1) * m0) := div_le_div_of_nonneg_right hnum (mul_pos hMp hm0p).le
        _ = 2 * m1 / (m0 + m1) := by field_simp [hMp.ne', hm0p.ne']
    have hcub : |z ^ 3 - z0 ^ 3| ≤ 3 * |z - z0| := by
      have hfac : z ^ 3 - z0 ^ 3 = (z - z0) * (z ^ 2 + z * z0 + z0 ^ 2) := by ring
      rw [hfac, abs_mul]
      have hq : |z ^ 2 + z * z0 + z0 ^ 2| ≤ 3 := by
        have h1 : |z ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg z]
        have h2 : |z * z0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg z0]
        have h3 : |z0 ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg z0]
        have ha := abs_add_le (z ^ 2 + z * z0) (z0 ^ 2)
        have hb := abs_add_le (z ^ 2) (z * z0)
        linarith
      nlinarith [abs_nonneg (z - z0)]
    have hdecomp : (d0 + d1) ^ 3 / (m0 + m1) ^ 2 - d0 ^ 3 / m0 ^ 2 =
        (m0 + m1) * (z ^ 3 - z0 ^ 3) + m1 * z0 ^ 3 := by
      simp only [z, z0]
      field_simp [hMp.ne', hm0p.ne']
      ring
    rw [hdecomp]
    have hterm1 : |(m0 + m1) * (z ^ 3 - z0 ^ 3)| ≤ 6 * m1 := by
      rw [abs_mul, abs_of_pos hMp]
      have h3 : |z ^ 3 - z0 ^ 3| ≤ 6 * m1 / (m0 + m1) :=
        calc |z ^ 3 - z0 ^ 3|
            ≤ 3 * |z - z0| := hcub
          _ ≤ 3 * (2 * m1 / (m0 + m1)) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
          _ = 6 * m1 / (m0 + m1) := by ring
      calc (m0 + m1) * |z ^ 3 - z0 ^ 3|
          ≤ (m0 + m1) * (6 * m1 / (m0 + m1)) := mul_le_mul_of_nonneg_left h3 hMp.le
        _ = 6 * m1 := by field_simp [hMp.ne']
    have hterm2 : |m1 * z0 ^ 3| ≤ m1 := by
      rw [abs_mul, abs_of_nonneg hm1, abs_pow]
      have : |z0| ^ 3 ≤ 1 := by
        calc |z0| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz0 3
          _ = 1 := by norm_num
      nlinarith
    exact le_trans (abs_add_le _ _) (by linarith)

private lemma sum_mul_const_add_eq_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0) (c : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    ∑ i, ∑ j, a i * b j * (c + f i + g j) = 0 := by
  have h1 : ∑ i, ∑ j, a i * b j * (c + f i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j, a i * b j * (c + f i) = (a i * (c + f i)) * ∑ j, b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hb, mul_zero]
  have h2 : ∑ i, ∑ j, a i * b j * g j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, a i * b j * g j = (b j * g j) * ∑ i, a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ha, mul_zero]
  calc ∑ i, ∑ j, a i * b j * (c + f i + g j)
      = ∑ i, ∑ j, (a i * b j * (c + f i) + a i * b j * g j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i, ∑ j, a i * b j * (c + f i)) + (∑ i, ∑ j, a i * b j * g j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ = 0 := by rw [h1, h2, add_zero]

private lemma abs_sum_subset_le_half {m : ℕ} (u a : Fin m → ℝ)
    (_hu : ∀ i, 0 ≤ u i) (hus : ∑ i, u i = 1)
    (ha : ∀ i, |a i| ≤ u i) (has : ∑ i, a i = 0) (P : Fin m → Prop) :
    |∑ i, if P i then a i else 0| ≤ 1 / 2 := by
  set s1 : ℝ := ∑ i, if P i then a i else 0
  set s2 : ℝ := ∑ i, if ¬ P i then a i else 0
  have hsum : s1 + s2 = 0 := by
    simp only [s1, s2, ← Finset.sum_add_distrib]
    have : ∀ i : Fin m, (if P i then a i else 0) + (if ¬ P i then a i else 0) = a i := by
      intro i
      by_cases h : P i <;> simp [h]
    simp_rw [this]
    exact has
  have hb1 : |s1| ≤ ∑ i, if P i then u i else 0 := by
    calc |s1|
        ≤ ∑ i, |if P i then a i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, if P i then u i else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h : P i <;> simp [h, ha i]
  have hb2 : |s1| ≤ ∑ i, if ¬ P i then u i else 0 := by
    have : s1 = -s2 := by linarith
    rw [this, abs_neg]
    calc |s2|
        ≤ ∑ i, |if ¬ P i then a i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, if ¬ P i then u i else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h : P i <;> simp [h, ha i]
  have husplit : (∑ i, if P i then u i else 0) + (∑ i, if ¬ P i then u i else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i : Fin m, (if P i then u i else 0) + (if ¬ P i then u i else 0) = u i := by
      intro i
      by_cases h : P i <;> simp [h]
    simp_rw [this]
    exact hus
  linarith

private noncomputable def weightedStepSum (f : ℝ → ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: rest => f x y + weightedStepSum f (y :: rest)
  | _ => 0

private lemma weightedStepSum_eq_zero_of_le {ts : List ℝ} (hsorted : ts.Pairwise (· ≤ ·))
    {α β : ℝ} (h : β ≤ α) :
    weightedStepSum (fun p q => if α ≤ p ∧ q ≤ β then q - p else 0) ts = 0 := by
  induction ts with
  | nil => simp [weightedStepSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [weightedStepSum]
    | cons y rest' =>
      have hp := List.pairwise_cons.mp hsorted
      have hxy : x ≤ y := hp.1 y (by simp)
      have hhead : (if α ≤ x ∧ y ≤ β then y - x else 0) = 0 := by
        by_cases hc : α ≤ x ∧ y ≤ β
        · simp only [hc.1, hc.2, and_self, ↓reduceIte]; linarith
        · simp [hc]
      simp only [weightedStepSum, hhead, zero_add]
      exact ih hp.2

private lemma max_sub_eq_weightedStepSum {ts : List ℝ} (hsorted : ts.Pairwise (· ≤ ·))
    {α β : ℝ} (hα : α ∈ ts) (hβ : β ∈ ts) :
    max 0 (β - α) = weightedStepSum (fun x y => if α ≤ x ∧ y ≤ β then y - x else 0) ts := by
  induction ts generalizing α β with
  | nil => simp at hα
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hα hβ
      subst hα; subst hβ
      simp [weightedStepSum]
    | cons y rest' =>
      have hp := List.pairwise_cons.mp hsorted
      have hxy : x ≤ y := hp.1 y (by simp)
      have htail : (y :: rest').Pairwise (· ≤ ·) := hp.2
      by_cases hβα : β ≤ α
      · rw [max_eq_left (by linarith), weightedStepSum_eq_zero_of_le hsorted hβα]
      · have hαβ : α < β := lt_of_not_ge hβα
        have hβ_mem : β = x ∨ β ∈ y :: rest' := List.mem_cons.mp hβ
        have hα_mem : α = x ∨ α ∈ y :: rest' := List.mem_cons.mp hα
        have hβ' : β ∈ y :: rest' := by
          rcases hβ_mem with rfl | hb
          · exfalso
            rcases hα_mem with rfl | ha
            · linarith
            · linarith [hp.1 α ha]
          · exact hb
        simp only [weightedStepSum]
        rcases hα_mem with rfl | hα'
        · have hyβ : y ≤ β := by
            rcases List.mem_cons.mp hβ' with rfl | hβ''
            · exact le_rfl
            · exact (List.pairwise_cons.mp htail).1 β hβ''
          have hhead : (if α ≤ α ∧ y ≤ β then y - α else 0) = y - α := by
            simp [hyβ]
          have hteq :
              weightedStepSum (fun p q => if α ≤ p ∧ q ≤ β then q - p else 0) (y :: rest') =
              weightedStepSum (fun p q => if y ≤ p ∧ q ≤ β then q - p else 0) (y :: rest') := by
            have hgen : ∀ l : List ℝ, (∀ z ∈ l, y ≤ z) →
                weightedStepSum (fun p q => if α ≤ p ∧ q ≤ β then q - p else 0) l =
                weightedStepSum (fun p q => if y ≤ p ∧ q ≤ β then q - p else 0) l := by
              intro l
              induction l with
              | nil => intro _; simp [weightedStepSum]
              | cons a l' ihl =>
                cases l' with
                | nil => intro _; simp [weightedStepSum]
                | cons b l'' =>
                  intro hyl
                  have hya : y ≤ a := hyl a (by simp)
                  have hαa : α ≤ a := le_trans hxy hya
                  simp only [weightedStepSum, hαa, hya, true_and]
                  congr 1
                  exact ihl fun z hz => hyl z (by simp [hz])
            exact hgen (y :: rest') fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_rfl
              · exact (List.pairwise_cons.mp htail).1 z hz'
          rw [hhead, hteq, ← ih htail (by simp) hβ']
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        · have hyα : y ≤ α := by
            rcases List.mem_cons.mp hα' with rfl | hα''
            · exact le_rfl
            · exact (List.pairwise_cons.mp htail).1 α hα''
          have hhead : (if α ≤ x ∧ y ≤ β then y - x else 0) = 0 := by
            by_cases hc : α ≤ x ∧ y ≤ β
            · simp only [hc.1, hc.2, and_self, ↓reduceIte]; linarith
            · simp [hc]
          rw [hhead, zero_add, ih htail hα' hβ']

private lemma weightedStepSum_sum_comm {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (ts : List ℝ) :
    ∑ i ∈ s, weightedStepSum (f i) ts =
      weightedStepSum (fun x y => ∑ i ∈ s, f i x y) ts := by
  induction ts with
  | nil => simp [weightedStepSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [weightedStepSum]
    | cons y rest' =>
      simp only [weightedStepSum, Finset.sum_add_distrib, ih]

private lemma weightedStepSum_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (ts : List ℝ) :
    weightedStepSum (fun x y => c * f x y) ts = c * weightedStepSum f ts := by
  induction ts with
  | nil => simp [weightedStepSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [weightedStepSum]
    | cons y rest' =>
      simp only [weightedStepSum, ih]
      ring

private lemma abs_weightedStepSum_le {ts : List ℝ} (hsorted : ts.Pairwise (· ≤ ·))
    (g : ℝ → ℝ → ℝ) (c : ℝ) (hc : ∀ x y, x ≤ y → |g x y| ≤ c * (y - x)) :
    |weightedStepSum g ts| ≤ c * weightedStepSum (fun x y => y - x) ts := by
  induction ts with
  | nil => simp [weightedStepSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [weightedStepSum]
    | cons y rest' =>
      have hp := List.pairwise_cons.mp hsorted
      have hxy : x ≤ y := hp.1 y (by simp)
      simp only [weightedStepSum]
      calc |g x y + weightedStepSum g (y :: rest')|
          ≤ |g x y| + |weightedStepSum g (y :: rest')| := abs_add_le _ _
        _ ≤ c * (y - x) + c * weightedStepSum (fun p q => q - p) (y :: rest') := by
              have h1 := hc x y hxy
              have h2 := ih hp.2
              linarith
        _ = c * ((y - x) + weightedStepSum (fun p q => q - p) (y :: rest')) := by ring

private lemma weightedStepSum_sub_eq {ts : List ℝ} (hsorted : ts.Pairwise (· ≤ ·))
    {L : ℝ} (hL0 : 0 ≤ L) (h0 : (0 : ℝ) ∈ ts) (hL : L ∈ ts)
    (hbounds : ∀ z ∈ ts, 0 ≤ z ∧ z ≤ L) :
    weightedStepSum (fun x y => y - x) ts = L := by
  have heq : weightedStepSum (fun x y => y - x) ts =
      weightedStepSum (fun x y => if (0 : ℝ) ≤ x ∧ y ≤ L then y - x else 0) ts := by
    have hgen : ∀ l : List ℝ, (∀ z ∈ l, 0 ≤ z ∧ z ≤ L) →
        weightedStepSum (fun x y => y - x) l =
        weightedStepSum (fun x y => if (0 : ℝ) ≤ x ∧ y ≤ L then y - x else 0) l := by
      intro l
      induction l with
      | nil => intro _; simp [weightedStepSum]
      | cons a l' ihl =>
        cases l' with
        | nil => intro _; simp [weightedStepSum]
        | cons b l'' =>
          intro hbl
          have ha0 : 0 ≤ a := (hbl a (by simp)).1
          have hbL : b ≤ L := (hbl b (by simp)).2
          simp only [weightedStepSum, ha0, hbL, and_self, ↓reduceIte]
          congr 1
          exact ihl fun z hz => hbl z (by simp [hz])
    exact hgen ts hbounds
  rw [heq, ← max_sub_eq_weightedStepSum hsorted h0 hL, sub_zero, max_eq_right hL0]

private lemma abs_rect_max_le {m n : ℕ} (u a : Fin m → ℝ) (v b : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hus : ∑ i, u i = 1) (ha : ∀ i, |a i| ≤ u i) (has : ∑ i, a i = 0)
    (hv : ∀ j, 0 ≤ v j) (hvs : ∑ j, v j = 1) (hb : ∀ j, |b j| ≤ v j) (hbs : ∑ j, b j = 0)
    (L : ℝ) (hL : 0 ≤ L) (X : Fin m → ℝ) (Y : Fin n → ℝ)
    (hX : ∀ i, -L ≤ X i ∧ X i ≤ 0) (hY : ∀ j, -L ≤ Y j ∧ Y j ≤ 0) :
    |∑ i, ∑ j, a i * b j * max 0 (L + X i + Y j)| ≤ L / 4 := by
  let S : Finset ℝ :=
    ({0, L} : Finset ℝ) ∪
      (Finset.univ.image fun i : Fin m => -X i) ∪
      (Finset.univ.image fun j : Fin n => L + Y j)
  let ts : List ℝ := S.sort (· ≤ ·)
  have hsorted : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hmem : ∀ z, z ∈ ts ↔ z ∈ S := fun z => Finset.mem_sort (· ≤ ·)
  have h0 : (0 : ℝ) ∈ ts := (hmem 0).mpr (by simp [S])
  have hLmem : L ∈ ts := (hmem L).mpr (by simp [S])
  have hXmem : ∀ i, -X i ∈ ts := fun i => (hmem (-X i)).mpr (by simp [S])
  have hYmem : ∀ j, L + Y j ∈ ts := fun j => (hmem (L + Y j)).mpr (by simp [S])
  have hbounds : ∀ z ∈ ts, 0 ≤ z ∧ z ≤ L := by
    intro z hz
    have hzS := (hmem z).mp hz
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hzS
    rcases hzS with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨le_rfl, hL⟩
    · exact ⟨hL, le_rfl⟩
    · exact ⟨by linarith [(hX i).2], by linarith [(hX i).1]⟩
    · exact ⟨by linarith [(hY j).1], by linarith [(hY j).2]⟩
  have hrewrite :
      ∑ i, ∑ j, a i * b j * max 0 (L + X i + Y j) =
        weightedStepSum (fun x y =>
          (y - x) * (∑ i, if -X i ≤ x then a i else 0) *
            (∑ j, if y ≤ L + Y j then b j else 0)) ts := by
    have hpt : ∀ i j,
        a i * b j * max 0 (L + X i + Y j) =
          weightedStepSum (fun x y =>
            a i * b j * (if -X i ≤ x ∧ y ≤ L + Y j then y - x else 0)) ts := by
      intro i j
      have harg : L + X i + Y j = (L + Y j) - (-X i) := by ring
      rw [harg, max_sub_eq_weightedStepSum hsorted (hXmem i) (hYmem j), weightedStepSum_const_mul]
    simp_rw [hpt, weightedStepSum_sum_comm]
    have hgen : ∀ l : List ℝ,
        weightedStepSum (fun x y => ∑ i, ∑ j, a i * b j *
          (if -X i ≤ x ∧ y ≤ L + Y j then y - x else 0)) l =
        weightedStepSum (fun x y => (y - x) * (∑ i, if -X i ≤ x then a i else 0) *
          (∑ j, if y ≤ L + Y j then b j else 0)) l := by
      intro l
      induction l with
      | nil => simp [weightedStepSum]
      | cons x rest ih =>
        cases rest with
        | nil => simp [weightedStepSum]
        | cons y rest' =>
          simp only [weightedStepSum, ih]
          congr 1
          have hfact :
              ∑ i : Fin m, ∑ j : Fin n, a i * b j *
                (if -X i ≤ x ∧ y ≤ L + Y j then y - x else 0) =
              ∑ i : Fin m, ∑ j : Fin n,
                (y - x) * (if -X i ≤ x then a i else 0) * (if y ≤ L + Y j then b j else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : -X i ≤ x <;> by_cases h2 : y ≤ L + Y j <;> simp [h1, h2]
            ring
          rw [hfact]
          calc ∑ i : Fin m, ∑ j : Fin n,
                  (y - x) * (if -X i ≤ x then a i else 0) * (if y ≤ L + Y j then b j else 0)
              = ∑ i : Fin m, ((y - x) * (if -X i ≤ x then a i else 0)) *
                  (∑ j : Fin n, if y ≤ L + Y j then b j else 0) :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = ((y - x) * ∑ i : Fin m, if -X i ≤ x then a i else 0) *
                  (∑ j : Fin n, if y ≤ L + Y j then b j else 0) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hgen ts
  rw [hrewrite]
  have hbd := abs_weightedStepSum_le hsorted
    (fun x y => (y - x) * (∑ i, if -X i ≤ x then a i else 0) *
      (∑ j, if y ≤ L + Y j then b j else 0))
    (1 / 4)
    (fun x y hxy => by
      have ha' := abs_sum_subset_le_half u a hu hus ha has (fun i => -X i ≤ x)
      have hb' := abs_sum_subset_le_half v b hv hvs hb hbs (fun j => y ≤ L + Y j)
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y - x)]
      have hprod : |∑ i, if -X i ≤ x then a i else 0| *
          |∑ j, if y ≤ L + Y j then b j else 0| ≤ 1 / 4 := by
        nlinarith [abs_nonneg (∑ i, if -X i ≤ x then a i else 0),
          abs_nonneg (∑ j, if y ≤ L + Y j then b j else 0)]
      nlinarith)
  rw [weightedStepSum_sub_eq hsorted hL h0 hLmem hbounds] at hbd
  linarith

private lemma abs_max_log_clamp (L a b : ℝ) (hL : 0 ≤ L) :
    |max 0 (L + a + b) - max 0 (L + max (-L) (min 0 a) + max (-L) (min 0 b))| ≤
      max 0 a + max 0 b := by
  set X : ℝ := max (-L) (min 0 a)
  set Y : ℝ := max (-L) (min 0 b)
  have hX0 : X ≤ 0 := max_le (by linarith) (min_le_left 0 a)
  have hY0 : Y ≤ 0 := max_le (by linarith) (min_le_left 0 b)
  have hlo : max 0 (L + X + Y) ≤ max 0 (L + a + b) := by
    by_cases ha : a < -L
    · have hXeq : X = -L := max_eq_left (le_trans (min_le_right 0 a) ha.le)
      rw [hXeq, max_eq_left (by linarith)]
      exact le_max_left 0 _
    · by_cases hb : b < -L
      · have hYeq : Y = -L := max_eq_left (le_trans (min_le_right 0 b) hb.le)
        rw [hYeq, max_eq_left (by linarith)]
        exact le_max_left 0 _
      · have hXa : X ≤ a := max_le (le_of_not_gt ha) (min_le_right 0 a)
        have hYb : Y ≤ b := max_le (le_of_not_gt hb) (min_le_right 0 b)
        exact max_le_max_left 0 (by linarith)
  have hhi : max 0 (L + a + b) ≤ max 0 (L + X + Y) + max 0 a + max 0 b := by
    have haX : a ≤ X + max 0 a := by
      have : min 0 a + max 0 a = a := by simp
      have : min 0 a ≤ X := le_max_right (-L) (min 0 a)
      linarith
    have hbY : b ≤ Y + max 0 b := by
      have : min 0 b + max 0 b = b := by simp
      have : min 0 b ≤ Y := le_max_right (-L) (min 0 b)
      linarith
    have hnn : 0 ≤ max 0 a := le_max_left 0 a
    have hnn2 : 0 ≤ max 0 b := le_max_left 0 b
    have hnn3 : 0 ≤ max 0 (L + X + Y) := le_max_left 0 _
    exact max_le (by linarith) (by linarith [le_max_right 0 (L + X + Y)])
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma abs_log_one_add_vs_max (ε p : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hp : 0 < p) :
    |Real.log (1 + (1 - ε) * p) - max 0 (Real.log p)| ≤ 1 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1e_lo : 1 / 2 ≤ 1 - ε := by linarith
  have h1e_hi : 1 - ε ≤ 1 := by linarith
  by_cases hp1 : p ≤ 1
  · rw [max_eq_left (Real.log_nonpos hp.le hp1), sub_zero]
    have hnn : 0 ≤ Real.log (1 + (1 - ε) * p) := Real.log_nonneg (by nlinarith)
    have hle : Real.log (1 + (1 - ε) * p) ≤ Real.log 2 :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    rw [abs_of_nonneg hnn]
    linarith
  · have hpgt : 1 < p := lt_of_not_ge hp1
    rw [max_eq_right (Real.log_nonneg hpgt.le)]
    have hlo : Real.log (p / 2) ≤ Real.log (1 + (1 - ε) * p) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hhi : Real.log (1 + (1 - ε) * p) ≤ Real.log (2 * p) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    rw [Real.log_div hp.ne' (by norm_num)] at hlo
    rw [Real.log_mul (by norm_num) hp.ne'] at hhi
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma upper_lin_h0 {m n : ℕ} (u0 a0 : Fin m → ℝ) (v0 b0 : Fin n → ℝ)
    (u1 : Fin m → ℝ) (v1 : Fin n → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hu0 : ∀ i, 0 ≤ u0 i) (ha0 : ∀ i, |a0 i| ≤ u0 i) (ha0s : ∑ i, a0 i = 0)
    (hv0 : ∀ j, 0 ≤ v0 j) (hb0 : ∀ j, |b0 j| ≤ v0 j) (hb0s : ∑ j, b0 j = 0)
    (hu1 : ∀ i, 0 ≤ u1 i) (hu1s : ∑ i, u1 i = 1)
    (hv1 : ∀ j, 0 ≤ v1 j) (hv1s : ∑ j, v1 j = 1) :
    |(1 - ε) * ∑ i, ∑ j, a0 i * b0 j *
      Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j))| ≤ ε := by
  have hzero := sum_mul_const_add_eq_zero a0 b0 ha0s hb0s
    (Real.log (1 - ε)) (fun i => Real.log (u0 i)) (fun j => Real.log (v0 j))
  have h1e : 0 < 1 - ε := by linarith
  have hrewrite :
      ∑ i, ∑ j, a0 i * b0 j * Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) =
      ∑ i, ∑ j, a0 i * b0 j *
        (Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
          (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j))) := by
    have : ∑ i, ∑ j, a0 i * b0 j *
        (Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
          (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j))) =
        (∑ i, ∑ j, a0 i * b0 j * Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j))) -
        (∑ i, ∑ j, a0 i * b0 j * (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hzero, sub_zero]
  rw [hrewrite, abs_mul, abs_of_pos h1e]
  calc (1 - ε) * |∑ i, ∑ j, a0 i * b0 j *
          (Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
            (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j)))|
      ≤ (1 - ε) * ∑ i : Fin m, ∑ j : Fin n, |a0 i * b0 j *
          (Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
            (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j)))| := by
          refine mul_le_mul_of_nonneg_left ?_ h1e.le
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i : Fin m, ∑ j : Fin n, (1 - ε) * |a0 i * b0 j *
          (Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
            (Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j)))| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ε * (u1 i * v1 j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases h0 : u0 i = 0 ∨ v0 j = 0
          · rcases h0 with hi | hj
            · have hai : a0 i = 0 := abs_nonpos_iff.mp (hi ▸ ha0 i)
              simp only [hai, zero_mul, abs_zero, mul_zero]
              exact mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j))
            · have hbj : b0 j = 0 := abs_nonpos_iff.mp (hj ▸ hb0 j)
              simp only [hbj, mul_zero, zero_mul, abs_zero]
              exact mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j))
          · push Not at h0
            have huip : 0 < u0 i := lt_of_le_of_ne (hu0 i) (Ne.symm h0.1)
            have hvjp : 0 < v0 j := lt_of_le_of_ne (hv0 j) (Ne.symm h0.2)
            set m0 := (1 - ε) * (u0 i * v0 j)
            set m1 := ε * (u1 i * v1 j)
            have hm0p : 0 < m0 := mul_pos h1e (mul_pos huip hvjp)
            have hm1n : 0 ≤ m1 := mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j))
            have hlog_m0 : Real.log m0 = Real.log (1 - ε) + Real.log (u0 i) + Real.log (v0 j) := by
              simp only [m0]
              rw [Real.log_mul h1e.ne' (mul_pos huip hvjp).ne',
                Real.log_mul huip.ne' hvjp.ne']
              ring
            have hr_nn : 0 ≤ m1 / m0 := div_nonneg hm1n hm0p.le
            have hdiff : Real.log (m0 + m1) - Real.log m0 = Real.log (1 + m1 / m0) := by
              have : m0 + m1 = m0 * (1 + m1 / m0) := by field_simp [hm0p.ne']
              rw [this, Real.log_mul hm0p.ne' (by linarith)]
              ring
            rw [← hlog_m0, hdiff, abs_mul, abs_mul,
              abs_of_nonneg (Real.log_nonneg (by linarith))]
            have hlog_le : Real.log (1 + m1 / m0) ≤ m1 / m0 := by
              have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + m1 / m0)
              linarith
            have hab : |a0 i| * |b0 j| ≤ u0 i * v0 j :=
              mul_le_mul (ha0 i) (hb0 j) (abs_nonneg _) huip.le
            calc (1 - ε) * (|a0 i| * |b0 j| * Real.log (1 + m1 / m0))
                ≤ (1 - ε) * (u0 i * v0 j * (m1 / m0)) := by
                    refine mul_le_mul_of_nonneg_left ?_ h1e.le
                    exact mul_le_mul hab hlog_le (Real.log_nonneg (by linarith))
                      (mul_nonneg huip.le hvjp.le)
              _ = m1 := by simp only [m0]; field_simp [hm0p.ne']
    _ = ε := by
          have : ∑ i : Fin m, ∑ j : Fin n, ε * (u1 i * v1 j) =
              ε * ((∑ i, u1 i) * (∑ j, v1 j)) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
          rw [this, hu1s, hv1s, mul_one, mul_one]

private lemma upper_lin_h1 {m n : ℕ} (u0 : Fin m → ℝ) (v0 : Fin n → ℝ)
    (u1 a1 : Fin m → ℝ) (v1 b1 : Fin n → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hu0 : ∀ i, 0 ≤ u0 i) (hu0s : ∑ i, u0 i = 1)
    (hv0 : ∀ j, 0 ≤ v0 j) (hv0s : ∑ j, v0 j = 1)
    (hu1 : ∀ i, 0 ≤ u1 i) (hu1s : ∑ i, u1 i = 1) (ha1 : ∀ i, |a1 i| ≤ u1 i) (ha1s : ∑ i, a1 i = 0)
    (hv1 : ∀ j, 0 ≤ v1 j) (hv1s : ∑ j, v1 j = 1) (hb1 : ∀ j, |b1 j| ≤ v1 j) (hb1s : ∑ j, b1 j = 0) :
    |∑ i, ∑ j, a1 i * b1 j *
      Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j))| ≤
      Real.log (1 / ε) / 4 + 3 := by
  set L : ℝ := Real.log (1 / ε)
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  let X : Fin m → ℝ := fun i =>
    if u1 i = 0 ∨ u0 i = 0 then -L else max (-L) (min 0 (Real.log (u0 i / u1 i)))
  let Y : Fin n → ℝ := fun j =>
    if v1 j = 0 ∨ v0 j = 0 then -L else max (-L) (min 0 (Real.log (v0 j / v1 j)))
  have hX : ∀ i, -L ≤ X i ∧ X i ≤ 0 := by
    intro i
    by_cases h : u1 i = 0 ∨ u0 i = 0
    · simp only [X, h, ↓reduceIte]; exact ⟨le_rfl, by linarith⟩
    · simp only [X, h, ↓reduceIte]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hY : ∀ j, -L ≤ Y j ∧ Y j ≤ 0 := by
    intro j
    by_cases h : v1 j = 0 ∨ v0 j = 0
    · simp only [Y, h, ↓reduceIte]; exact ⟨le_rfl, by linarith⟩
    · simp only [Y, h, ↓reduceIte]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hzero := sum_mul_const_add_eq_zero a1 b1 ha1s hb1s
    (Real.log ε) (fun i => Real.log (u1 i)) (fun j => Real.log (v1 j))
  let F : Fin m → Fin n → ℝ := fun i j =>
    Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) -
      (Real.log ε + Real.log (u1 i) + Real.log (v1 j))
  let G : Fin m → Fin n → ℝ := fun i j => max 0 (L + X i + Y j)
  have hrewrite :
      ∑ i, ∑ j, a1 i * b1 j * Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)) =
      (∑ i, ∑ j, a1 i * b1 j * G i j) + (∑ i, ∑ j, a1 i * b1 j * (F i j - G i j)) := by
    have hsplit :
        (∑ i, ∑ j, a1 i * b1 j * G i j) + (∑ i, ∑ j, a1 i * b1 j * (F i j - G i j)) =
        (∑ i, ∑ j, a1 i * b1 j * Real.log ((1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j))) -
        (∑ i, ∑ j, a1 i * b1 j * (Real.log ε + Real.log (u1 i) + Real.log (v1 j))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [F]; ring
    rw [hsplit, hzero, sub_zero]
  rw [hrewrite]
  have hGbd := abs_rect_max_le u1 a1 v1 b1 hu1 hu1s ha1 ha1s hv1 hv1s hb1 hb1s L hL X Y hX hY
  have herr : |∑ i, ∑ j, a1 i * b1 j * (F i j - G i j)| ≤ 3 := by
    calc |∑ i, ∑ j, a1 i * b1 j * (F i j - G i j)|
        ≤ ∑ i : Fin m, ∑ j : Fin n, |a1 i * b1 j * (F i j - G i j)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, (u1 i * v1 j + u0 i * v1 j + u1 i * v0 j) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hrhs_nn : 0 ≤ u1 i * v1 j + u0 i * v1 j + u1 i * v0 j := by
              nlinarith [hu0 i, hv0 j, hu1 i, hv1 j]
            by_cases h1 : u1 i = 0 ∨ v1 j = 0
            · rcases h1 with hi | hj
              · have hai : a1 i = 0 := abs_nonpos_iff.mp (hi ▸ ha1 i)
                simp only [hai, zero_mul, abs_zero]
                exact hrhs_nn
              · have hbj : b1 j = 0 := abs_nonpos_iff.mp (hj ▸ hb1 j)
                simp only [hbj, mul_zero, zero_mul, abs_zero]
                exact hrhs_nn
            · push Not at h1
              have hu1p : 0 < u1 i := lt_of_le_of_ne (hu1 i) (Ne.symm h1.1)
              have hv1p : 0 < v1 j := lt_of_le_of_ne (hv1 j) (Ne.symm h1.2)
              set m1 := ε * (u1 i * v1 j)
              set m0 := (1 - ε) * (u0 i * v0 j)
              have hm1p : 0 < m1 := mul_pos hε0 (mul_pos hu1p hv1p)
              have hlog_m1 : Real.log m1 = Real.log ε + Real.log (u1 i) + Real.log (v1 j) := by
                simp only [m1]
                rw [Real.log_mul hε0.ne' (mul_pos hu1p hv1p).ne',
                  Real.log_mul hu1p.ne' hv1p.ne']
                ring
              have hF_eq : F i j = Real.log (1 + m0 / m1) := by
                simp only [F, ← hlog_m1]
                have hsum : m0 + m1 = m1 * (1 + m0 / m1) := by field_simp [hm1p.ne']; ring
                rw [show (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j) = m0 + m1 from rfl,
                  hsum, Real.log_mul hm1p.ne' (by
                    have : 0 ≤ m0 / m1 := div_nonneg (mul_nonneg (by linarith)
                      (mul_nonneg (hu0 i) (hv0 j))) hm1p.le
                    linarith)]
                ring
              by_cases h0 : u0 i = 0 ∨ v0 j = 0
              · have hm0z : m0 = 0 := by
                  simp only [m0]
                  rcases h0 with hi | hj
                  · simp [hi]
                  · simp [hj]
                have hFz : F i j = 0 := by rw [hF_eq, hm0z]; simp
                have hGz : G i j = 0 := by
                  simp only [G]
                  rcases h0 with hi | hj
                  · have : X i = -L := by simp [X, hi]
                    rw [this]
                    exact max_eq_left (by linarith [(hY j).2])
                  · have : Y j = -L := by simp [Y, hj]
                    rw [this]
                    exact max_eq_left (by linarith [(hX i).2])
                simp only [hFz, hGz, sub_self, mul_zero, abs_zero]
                exact hrhs_nn
              · push Not at h0
                have hu0p : 0 < u0 i := lt_of_le_of_ne (hu0 i) (Ne.symm h0.1)
                have hv0p : 0 < v0 j := lt_of_le_of_ne (hv0 j) (Ne.symm h0.2)
                set r0 := u0 i / u1 i
                set s0 := v0 j / v1 j
                have hr0p : 0 < r0 := div_pos hu0p hu1p
                have hs0p : 0 < s0 := div_pos hv0p hv1p
                set p := r0 * s0 / ε
                have hpp : 0 < p := div_pos (mul_pos hr0p hs0p) hε0
                have hratio : m0 / m1 = (1 - ε) * p := by
                  simp only [m0, m1, p, r0, s0]
                  field_simp [hε0.ne', hu1p.ne', hv1p.ne']
                have hFbd1 : |F i j - max 0 (Real.log p)| ≤ 1 := by
                  rw [hF_eq, hratio]
                  exact abs_log_one_add_vs_max ε p hε0 hε1 hpp
                have hlogp : Real.log p = L + Real.log r0 + Real.log s0 := by
                  simp only [p, L]
                  rw [Real.log_div (mul_pos hr0p hs0p).ne' hε0.ne',
                    Real.log_mul hr0p.ne' hs0p.ne', Real.log_div one_ne_zero hε0.ne',
                    Real.log_one]
                  ring
                have hGeq : G i j = max 0 (L + max (-L) (min 0 (Real.log r0)) +
                    max (-L) (min 0 (Real.log s0))) := by
                  simp only [G, X, Y, h1.1, h0.1, h1.2, h0.2, or_self, ↓reduceIte, r0, s0]
                have hFbd2 : |max 0 (Real.log p) - G i j| ≤
                    max 0 (Real.log r0) + max 0 (Real.log s0) := by
                  rw [hlogp, hGeq]
                  exact abs_max_log_clamp L (Real.log r0) (Real.log s0) hL
                have hlr : max 0 (Real.log r0) ≤ r0 :=
                  max_le hr0p.le (by linarith [Real.log_le_sub_one_of_pos hr0p])
                have hls : max 0 (Real.log s0) ≤ s0 :=
                  max_le hs0p.le (by linarith [Real.log_le_sub_one_of_pos hs0p])
                have hFG : |F i j - G i j| ≤ 1 + r0 + s0 := by
                  have htri := abs_sub_le (F i j) (max 0 (Real.log p)) (G i j)
                  linarith
                rw [abs_mul, abs_mul]
                have hab : |a1 i| * |b1 j| ≤ u1 i * v1 j :=
                  mul_le_mul (ha1 i) (hb1 j) (abs_nonneg _) hu1p.le
                calc |a1 i| * |b1 j| * |F i j - G i j|
                    ≤ (u1 i * v1 j) * (1 + r0 + s0) :=
                        mul_le_mul hab hFG (abs_nonneg _) (mul_nonneg hu1p.le hv1p.le)
                  _ = u1 i * v1 j + u0 i * v1 j + u1 i * v0 j := by
                        simp only [r0, s0]
                        field_simp [hu1p.ne', hv1p.ne']
      _ = 3 := by
            have hsum_prod : ∀ (f : Fin m → ℝ) (g : Fin n → ℝ),
                ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
              intro f g
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            simp_rw [Finset.sum_add_distrib, hsum_prod, hu0s, hv0s, hu1s, hv1s]
            norm_num
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma info_diff_eq_sum {m n : ℕ}
    (u0 a0 u1 a1 : Fin m → ℝ) (v0 b0 v1 b1 : Fin n → ℝ) (ε d : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2)
    (hu0 : ∀ i, 0 ≤ u0 i) (ha0 : ∀ i, |a0 i| ≤ u0 i) (ha0s : ∑ i, a0 i = 0)
    (hu1 : ∀ i, 0 ≤ u1 i) (ha1 : ∀ i, |a1 i| ≤ u1 i) (ha1s : ∑ i, a1 i = 0)
    (hv0 : ∀ j, 0 ≤ v0 j) (hb0 : ∀ j, |b0 j| ≤ v0 j) (hb0s : ∑ j, b0 j = 0)
    (hv1 : ∀ j, 0 ≤ v1 j) (hb1 : ∀ j, |b1 j| ≤ v1 j) (hb1s : ∑ j, b1 j = 0) :
    let M : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)
    let D : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)
    let p := fun (r : ℝ) (i : Fin m) (j : Fin n) => M i j + r * D i j
    (∑ i, ∑ j, if p d i j = 0 then (0 : ℝ) else
        p d i j * Real.log (p d i j / ((∑ b, p d i b) * (∑ a, p d a j)))) -
    (∑ i, ∑ j, if p (-d) i j = 0 then (0 : ℝ) else
        p (-d) i j * Real.log (p (-d) i j / ((∑ b, p (-d) i b) * (∑ a, p (-d) a j)))) =
    ∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
      (M i j - d * D i j) * Real.log (M i j - d * D i j)) := by
  intro M D p
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by
    simp only [M]
    exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg (hu0 i) (hv0 j)))
      (mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j)))
  have hD_le : ∀ i j, |D i j| ≤ M i j := fun i j => by
    simp only [M, D]
    calc |(1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)|
        ≤ |(1 - ε) * (a0 i * b0 j)| + |ε * (a1 i * b1 j)| := abs_add_le _ _
      _ = (1 - ε) * (|a0 i| * |b0 j|) + ε * (|a1 i| * |b1 j|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hε0]
      _ ≤ (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j) := by
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul (ha0 i) (hb0 j) (abs_nonneg _) (hu0 i)) (by linarith : 0 ≤ 1 - ε)
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul (ha1 i) (hb1 j) (abs_nonneg _) (hu1 i)) hε0.le
            linarith
  have hD_row : ∀ i, ∑ j, D i j = 0 := fun i => by
    simp only [D, Finset.sum_add_distrib]
    have h0 : ∑ j, (1 - ε) * (a0 i * b0 j) = (1 - ε) * a0 i * ∑ j, b0 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h1 : ∑ j, ε * (a1 i * b1 j) = ε * a1 i * ∑ j, b1 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h0, h1, hb0s, hb1s]; ring
  have hD_col : ∀ j, ∑ i, D i j = 0 := fun j => by
    simp only [D, Finset.sum_add_distrib]
    have h0 : ∑ i, (1 - ε) * (a0 i * b0 j) = (1 - ε) * b0 j * ∑ i, a0 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h1 : ∑ i, ε * (a1 i * b1 j) = ε * b1 j * ∑ i, a1 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h0, h1, ha0s, ha1s]; ring
  have hrow : ∀ r i, ∑ j, p r i j = ∑ j, M i j := fun r i => by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hD_row i, mul_zero, add_zero]
  have hcol : ∀ r j, ∑ i, p r i j = ∑ i, M i j := fun r j => by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hD_col j, mul_zero, add_zero]
  have hsingle : ∀ r, |r| ≤ 1 / 2 →
      (∑ i, ∑ j, if p r i j = 0 then (0 : ℝ) else
        p r i j * Real.log (p r i j / ((∑ b, p r i b) * (∑ a, p r a j)))) =
      (∑ i, ∑ j, p r i j * Real.log (p r i j)) -
      (∑ i, (∑ b, M i b) * Real.log (∑ b, M i b)) -
      (∑ j, (∑ a, M a j) * Real.log (∑ a, M a j)) := by
    intro r hr
    have hp_nn : ∀ i j, 0 ≤ p r i j := fun i j => by
      have : |r * D i j| ≤ M i j := by
        rw [abs_mul]
        nlinarith [hD_le i j, hM_nn i j, abs_nonneg r]
      simp only [p]
      linarith [(abs_le.mp this).1]
    have hpt : ∀ i j,
        (if p r i j = 0 then (0 : ℝ) else
          p r i j * Real.log (p r i j / ((∑ b, p r i b) * (∑ a, p r a j)))) =
        p r i j * Real.log (p r i j) -
        p r i j * Real.log (∑ b, M i b) -
        p r i j * Real.log (∑ a, M a j) := by
      intro i j
      rw [hrow r i, hcol r j]
      by_cases h0 : p r i j = 0
      · simp [h0]
      · have hpos : 0 < p r i j := lt_of_le_of_ne (hp_nn i j) (Ne.symm h0)
        have hrm : 0 < ∑ b, M i b := by
          rw [← hrow r i]
          exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b _ => hp_nn i b) (Finset.mem_univ j))
        have hcm : 0 < ∑ a, M a j := by
          rw [← hcol r j]
          exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a _ => hp_nn a j) (Finset.mem_univ i))
        simp only [h0, ↓reduceIte]
        rw [Real.log_div hpos.ne' (mul_pos hrm hcm).ne', Real.log_mul hrm.ne' hcm.ne']
        ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow r i]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol r j]
  rw [hsingle d (by rw [abs_of_pos hd0]; exact hd1),
    hsingle (-d) (by rw [abs_neg, abs_of_pos hd0]; exact hd1)]
  have hsub :
      (∑ i, ∑ j, p d i j * Real.log (p d i j)) -
      (∑ i, ∑ j, p (-d) i j * Real.log (p (-d) i j)) =
      ∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
        (M i j - d * D i j) * Real.log (M i j - d * D i j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [p]; ring_nf
  linarith

private lemma pair_sum_eq (r : ℝ) (k00 k01 k10 k11 : ℝ) :
    let s := fun x : Bool => if x then (1 : ℝ) else -1
    let u := (k00 + k01) / 2
    let a := (k00 - k01) / 2
    let v := (k10 + k11) / 2
    let b := (k10 - k11) / 2
    (∑ x : Bool, ∑ y : Bool, (1 + r * s x * s y) / 4 *
      (if x then k00 else k01) * (if y then k10 else k11)) = u * v + r * a * b := by
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma info_approx {m n : ℕ}
    (u0 a0 u1 a1 : Fin m → ℝ) (v0 b0 v1 b1 : Fin n → ℝ) (ε d : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2)
    (hu0 : ∀ i, 0 ≤ u0 i) (hu0s : ∑ i, u0 i = 1) (ha0 : ∀ i, |a0 i| ≤ u0 i) (ha0s : ∑ i, a0 i = 0)
    (hu1 : ∀ i, 0 ≤ u1 i) (hu1s : ∑ i, u1 i = 1) (ha1 : ∀ i, |a1 i| ≤ u1 i) (ha1s : ∑ i, a1 i = 0)
    (hv0 : ∀ j, 0 ≤ v0 j) (hv0s : ∑ j, v0 j = 1) (hb0 : ∀ j, |b0 j| ≤ v0 j) (hb0s : ∑ j, b0 j = 0)
    (hv1 : ∀ j, 0 ≤ v1 j) (hv1s : ∑ j, v1 j = 1) (hb1 : ∀ j, |b1 j| ≤ v1 j) (hb1s : ∑ j, b1 j = 0) :
    let M : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)
    let D : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)
    let C0 : ℝ := (∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2) *
      (∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2)
    |(∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
        (M i j - d * D i j) * Real.log (M i j - d * D i j))) -
      (2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) - d ^ 3 / 3 * (1 - ε) * C0)| ≤
      (7 / 3 : ℝ) * d ^ 3 * ε + d ^ 5 := by
  intro M D C0
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by
    simp only [M]
    exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg (hu0 i) (hv0 j)))
      (mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j)))
  have hD_le : ∀ i j, |D i j| ≤ M i j := fun i j => by
    simp only [M, D]
    calc |(1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)|
        ≤ |(1 - ε) * (a0 i * b0 j)| + |ε * (a1 i * b1 j)| := abs_add_le _ _
      _ = (1 - ε) * (|a0 i| * |b0 j|) + ε * (|a1 i| * |b1 j|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hε0]
      _ ≤ (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j) := by
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul (ha0 i) (hb0 j) (abs_nonneg _) (hu0 i)) (by linarith : 0 ≤ 1 - ε)
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul (ha1 i) (hb1 j) (abs_nonneg _) (hu1 i)) hε0.le
            linarith
  have hsum_prod : ∀ (f : Fin m → ℝ) (g : Fin n → ℝ),
      ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
    intro f g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hM_sum : ∑ i, ∑ j, M i j = 1 := by
    have hsplit : ∑ i, ∑ j, M i j =
        (1 - ε) * (∑ i, ∑ j, u0 i * v0 j) + ε * (∑ i, ∑ j, u1 i * v1 j) := by
      simp only [M, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsplit, hsum_prod, hsum_prod, hu0s, hv0s, hu1s, hv1s]
    ring
  have hstep1 :
      |(∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
          (M i j - d * D i j) * Real.log (M i j - d * D i j))) -
        (2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) -
          d ^ 3 / 3 * (∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2))| ≤
      d ^ 5 := by
    have hD_sum : ∑ i, ∑ j, 2 * d * D i j = 0 := by
      have hsplit : ∑ i, ∑ j, D i j =
          (1 - ε) * (∑ i, ∑ j, a0 i * b0 j) + ε * (∑ i, ∑ j, a1 i * b1 j) := by
        simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h0 : ∑ i, ∑ j, D i j = 0 := by
        rw [hsplit, hsum_prod, hsum_prod, ha0s, hb0s, ha1s, hb1s]; ring
      have hpull : ∑ i, ∑ j, 2 * d * D i j = 2 * d * ∑ i, ∑ j, D i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hpull, h0, mul_zero]
    have hre :
        (∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
            (M i j - d * D i j) * Real.log (M i j - d * D i j))) -
          (2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) -
            d ^ 3 / 3 * (∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2)) =
        ∑ i, ∑ j, (((M i j + d * D i j) * Real.log (M i j + d * D i j) -
            (M i j - d * D i j) * Real.log (M i j - d * D i j)) -
          (2 * d * D i j * Real.log (M i j) + 2 * d * D i j -
            if M i j = 0 then (0 : ℝ) else d ^ 3 / 3 * ((D i j) ^ 3 / (M i j) ^ 2))) := by
      have hrew :
          ∑ i, ∑ j, (((M i j + d * D i j) * Real.log (M i j + d * D i j) -
              (M i j - d * D i j) * Real.log (M i j - d * D i j)) -
            (2 * d * D i j * Real.log (M i j) + 2 * d * D i j -
              if M i j = 0 then (0 : ℝ) else d ^ 3 / 3 * ((D i j) ^ 3 / (M i j) ^ 2))) =
          (∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
              (M i j - d * D i j) * Real.log (M i j - d * D i j))) -
            (2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) + (∑ i, ∑ j, 2 * d * D i j) -
              d ^ 3 / 3 * (∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : M i j = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]; ring
      rw [hrew, hD_sum, add_zero]
    rw [hre]
    calc |∑ i, ∑ j, (((M i j + d * D i j) * Real.log (M i j + d * D i j) -
              (M i j - d * D i j) * Real.log (M i j - d * D i j)) -
            (2 * d * D i j * Real.log (M i j) + 2 * d * D i j -
              if M i j = 0 then (0 : ℝ) else d ^ 3 / 3 * ((D i j) ^ 3 / (M i j) ^ 2)))|
        ≤ ∑ i, ∑ j, |((M i j + d * D i j) * Real.log (M i j + d * D i j) -
              (M i j - d * D i j) * Real.log (M i j - d * D i j)) -
            (2 * d * D i j * Real.log (M i j) + 2 * d * D i j -
              if M i j = 0 then (0 : ℝ) else d ^ 3 / 3 * ((D i j) ^ 3 / (M i j) ^ 2))| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, M i j * d ^ 5 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              cell_diff_approx (M i j) (D i j) d (hM_nn i j) (hD_le i j) hd0 hd1
      _ = (∑ i, ∑ j, M i j) * d ^ 5 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = d ^ 5 := by rw [hM_sum, one_mul]
  have hC0_eq :
      (1 - ε) * C0 =
        ∑ i, ∑ j, if (1 - ε) * (u0 i * v0 j) = 0 then (0 : ℝ)
          else ((1 - ε) * (a0 i * b0 j)) ^ 3 / ((1 - ε) * (u0 i * v0 j)) ^ 2 := by
    have h1e : 0 < 1 - ε := by linarith
    simp only [C0, ← hsum_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : u0 i = 0
    · simp [hi]
    · by_cases hj : v0 j = 0
      · simp [hj]
      · have hp : (1 - ε) * (u0 i * v0 j) ≠ 0 := mul_ne_zero h1e.ne' (mul_ne_zero hi hj)
        simp only [hi, hj, hp, ↓reduceIte]
        field_simp [h1e.ne', hi, hj]
  have hstep2 :
      |(∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2) - (1 - ε) * C0| ≤
      7 * ε := by
    rw [hC0_eq, ← Finset.sum_sub_distrib]
    calc |∑ i, ((∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2) -
            (∑ j, if (1 - ε) * (u0 i * v0 j) = 0 then (0 : ℝ)
              else ((1 - ε) * (a0 i * b0 j)) ^ 3 / ((1 - ε) * (u0 i * v0 j)) ^ 2))|
        ≤ ∑ i, ∑ j, |(if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2) -
            (if (1 - ε) * (u0 i * v0 j) = 0 then (0 : ℝ)
              else ((1 - ε) * (a0 i * b0 j)) ^ 3 / ((1 - ε) * (u0 i * v0 j)) ^ 2)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, 7 * (ε * (u1 i * v1 j)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact abs_cubic_perturb ((1 - ε) * (u0 i * v0 j)) ((1 - ε) * (a0 i * b0 j))
              (ε * (u1 i * v1 j)) (ε * (a1 i * b1 j))
              (mul_nonneg (by linarith) (mul_nonneg (hu0 i) (hv0 j)))
              (by rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul (ha0 i) (hb0 j) (abs_nonneg _) (hu0 i)) (by linarith))
              (mul_nonneg hε0.le (mul_nonneg (hu1 i) (hv1 j)))
              (by rw [abs_mul, abs_mul, abs_of_pos hε0]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul (ha1 i) (hb1 j) (abs_nonneg _) (hu1 i)) hε0.le)
      _ = 7 * ε * (∑ i, ∑ j, u1 i * v1 j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = 7 * ε := by rw [hsum_prod, hu1s, hv1s]; ring
  set X1 := ∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
      (M i j - d * D i j) * Real.log (M i j - d * D i j))
  set X2 := 2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) -
      d ^ 3 / 3 * (∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2)
  set X3 := 2 * d * (∑ i, ∑ j, D i j * Real.log (M i j)) - d ^ 3 / 3 * (1 - ε) * C0
  have h23 : |X2 - X3| ≤ (7 / 3 : ℝ) * d ^ 3 * ε := by
    have heq : X2 - X3 = -(d ^ 3 / 3) *
        ((∑ i, ∑ j, if M i j = 0 then (0 : ℝ) else (D i j) ^ 3 / (M i j) ^ 2) - (1 - ε) * C0) := by
      simp only [X2, X3]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
    nlinarith [pow_pos hd0 3]
  have htri := abs_sub_le X1 X2 X3
  linarith

private lemma kernel_stats {m : ℕ} (K : Bool → Bool → Fin m → ℝ)
    (hK : ∀ h x, (∀ i, 0 ≤ K h x i) ∧ (∑ i, K h x i) = 1) (h : Bool) :
    let u := fun i => (K h true i + K h false i) / 2
    let a := fun i => (K h true i - K h false i) / 2
    (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ (∀ i, |a i| ≤ u i) ∧ (∑ i, a i = 0) := by
  refine ⟨fun i => by linarith [(hK h true).1 i, (hK h false).1 i], ?_,
    fun i => by
      rw [abs_le]
      exact ⟨by linarith [(hK h true).1 i, (hK h false).1 i],
        by linarith [(hK h true).1 i, (hK h false).1 i]⟩, ?_⟩
  · have h1 := (hK h true).2
    have h2 := (hK h false).2
    calc ∑ i, (K h true i + K h false i) / 2
        = ((∑ i, K h true i) + (∑ i, K h false i)) / 2 := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ = 1 := by rw [h1, h2]; norm_num
  · have h1 := (hK h true).2
    have h2 := (hK h false).2
    calc ∑ i, (K h true i - K h false i) / 2
        = ((∑ i, K h true i) - (∑ i, K h false i)) / 2 := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = 0 := by rw [h1, h2]; norm_num

private noncomputable def witK : Bool → Bool → Fin 3 → ℝ
  | false, true, ⟨0, _⟩ => 1
  | false, true, ⟨1, _⟩ => 0
  | false, true, ⟨2, _⟩ => 0
  | false, false, ⟨0, _⟩ => 1 / 3
  | false, false, ⟨1, _⟩ => 2 / 3
  | false, false, ⟨2, _⟩ => 0
  | true, true, ⟨0, _⟩ => 1
  | true, true, ⟨1, _⟩ => 0
  | true, true, ⟨2, _⟩ => 0
  | true, false, ⟨0, _⟩ => 0
  | true, false, ⟨1, _⟩ => 0
  | true, false, ⟨2, _⟩ => 1

private noncomputable def witL : Bool → Bool → Fin 3 → ℝ
  | false, true, ⟨0, _⟩ => 1
  | false, true, ⟨1, _⟩ => 0
  | false, true, ⟨2, _⟩ => 0
  | false, false, ⟨0, _⟩ => 1 / 3
  | false, false, ⟨1, _⟩ => 2 / 3
  | false, false, ⟨2, _⟩ => 0
  | true, true, ⟨0, _⟩ => 0
  | true, true, ⟨1, _⟩ => 0
  | true, true, ⟨2, _⟩ => 1
  | true, false, ⟨0, _⟩ => 1
  | true, false, ⟨1, _⟩ => 0
  | true, false, ⟨2, _⟩ => 0

private lemma witK_ok : ∀ h x, (∀ i, 0 ≤ witK h x i) ∧ (∑ i, witK h x i) = 1 := by
  intro h x
  cases h <;> cases x <;> constructor
  · intro i; fin_cases i <;> norm_num [witK]
  · simp [Fin.sum_univ_three, witK]; norm_num
  · intro i; fin_cases i <;> norm_num [witK]
  · simp [Fin.sum_univ_three, witK]
  · intro i; fin_cases i <;> norm_num [witK]
  · simp [Fin.sum_univ_three, witK]
  · intro i; fin_cases i <;> norm_num [witK]
  · simp [Fin.sum_univ_three, witK]

private lemma witL_ok : ∀ h x, (∀ i, 0 ≤ witL h x i) ∧ (∑ i, witL h x i) = 1 := by
  intro h x
  cases h <;> cases x <;> constructor
  · intro i; fin_cases i <;> norm_num [witL]
  · simp [Fin.sum_univ_three, witL]; norm_num
  · intro i; fin_cases i <;> norm_num [witL]
  · simp [Fin.sum_univ_three, witL]
  · intro i; fin_cases i <;> norm_num [witL]
  · simp [Fin.sum_univ_three, witL]
  · intro i; fin_cases i <;> norm_num [witL]
  · simp [Fin.sum_univ_three, witL]

private lemma wit_lin_step (ε m00 : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hm00 : m00 = (1 - ε) * (4 / 9) + ε / 4) :
    (1 - ε) / 9 * (Real.log m00 - Real.log ((1 - ε) * (4 / 9))) +
      ε / 4 * (Real.log (ε / 4) - Real.log m00) ≤
    ε / 16 - ε / 4 * Real.log (1 / ε) := by
  have h1e : 0 < 1 - ε := by linarith
  have hm00_pos : 0 < m00 := by linarith
  have hd_pos : 0 < (1 - ε) * (4 / 9) := mul_pos h1e (by norm_num)
  have hr_nn : 0 ≤ (ε / 4) / ((1 - ε) * (4 / 9)) := div_nonneg (by linarith) hd_pos.le
  have hlog0 : (1 - ε) / 9 * (Real.log m00 - Real.log ((1 - ε) * (4 / 9))) ≤ ε / 16 := by
    have heq : Real.log m00 - Real.log ((1 - ε) * (4 / 9)) =
        Real.log (1 + (ε / 4) / ((1 - ε) * (4 / 9))) := by
      rw [← Real.log_div hm00_pos.ne' hd_pos.ne', hm00]
      congr 1
      field_simp [hd_pos.ne']
    rw [heq]
    have hle : Real.log (1 + (ε / 4) / ((1 - ε) * (4 / 9))) ≤
        (ε / 4) / ((1 - ε) * (4 / 9)) := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (ε / 4) / ((1 - ε) * (4 / 9)))
      linarith
    calc (1 - ε) / 9 * Real.log (1 + (ε / 4) / ((1 - ε) * (4 / 9)))
        ≤ (1 - ε) / 9 * ((ε / 4) / ((1 - ε) * (4 / 9))) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg h1e.le (by norm_num))
      _ = ε / 16 := by field_simp [h1e.ne']; ring
  have hlog1 : ε / 4 * (Real.log (ε / 4) - Real.log m00) ≤
      -(ε / 4) * Real.log (1 / ε) := by
    have h4M : 1 ≤ 4 * m00 := by linarith
    have hlog_eq : Real.log (ε / 4) - Real.log m00 =
        -Real.log (1 / ε) - Real.log (4 * m00) := by
      rw [Real.log_div hε0.ne' (by norm_num), Real.log_div one_ne_zero hε0.ne',
        Real.log_one, Real.log_mul (by norm_num) hm00_pos.ne']
      ring
    rw [hlog_eq]
    have hnn : 0 ≤ Real.log (4 * m00) := Real.log_nonneg h4M
    have hterm_nn : 0 ≤ ε / 4 * Real.log (4 * m00) := mul_nonneg (by linarith) hnn
    have hdist : ε / 4 * (-Real.log (1 / ε) - Real.log (4 * m00)) =
        -(ε / 4) * Real.log (1 / ε) - ε / 4 * Real.log (4 * m00) := by ring
    linarith
  linarith

private lemma arith_lb (S Lin L d ε : ℝ) (hd0 : 0 < d) (hd3 : d ^ 3 ≤ d) (hε0 : 0 < ε)
    (happrox : |S - (Lin - d ^ 3 / 3 * (1 - ε) * (1 / 16))| ≤ 7 / 3 * d ^ 3 * ε + d ^ 5)
    (hlin : Lin ≤ -(d * ε / 2 * L) + d * ε / 8) :
    d ^ 3 / 48 + d * ε / 2 * L - 12 * (d * ε + d ^ 5) ≤ |S| := by
  have hhi := (abs_le.mp happrox).2
  have hd3e : d ^ 3 * ε ≤ d * ε := mul_le_mul_of_nonneg_right hd3 hε0.le
  have hde_nn : 0 ≤ d * ε := mul_nonneg hd0.le hε0.le
  have hd5_nn : 0 ≤ d ^ 5 := pow_nonneg hd0.le 5
  have hd3e_nn : 0 ≤ d ^ 3 * ε := mul_nonneg (pow_nonneg hd0.le 3) hε0.le
  have hcub_eq : d ^ 3 / 3 * (1 - ε) * (1 / 16) = d ^ 3 / 48 - d ^ 3 * ε / 48 := by ring
  have hS_ub : S ≤ -(d ^ 3 / 48 + d * ε / 2 * L) + 12 * (d * ε + d ^ 5) := by
    linarith only [hhi, hlin, hd3e, hde_nn, hd5_nn, hd3e_nn, hcub_eq]
  exact le_trans (by linarith only [hS_ub]) (neg_le_abs S)

end Helpers

theorem Conjectures.TriangleLogSaving.Ti01 : (open scoped Classical in
let s := fun x : Bool => if x then (1:ℝ) else -1
let ok := fun (m : ℕ) (K : Bool → Bool → Fin m → ℝ) =>
 ∀ h x, (∀ i, 0 ≤ K h x i) ∧ (∑ i, K h x i) = 1
let info := fun (m n : ℕ) (K : Bool → Bool → Fin m → ℝ)
 (L : Bool → Bool → Fin n → ℝ) (ε r : ℝ) =>
 let p := fun i j => ∑ h : Bool, (if h then ε else 1-ε) *
  (∑ x : Bool, ∑ y : Bool, (1+r*s x*s y)/4 * K h x i * L h y j)
 ∑ i, ∑ j, if p i j = 0 then (0:ℝ) else
   p i j * Real.log (p i j / ((∑ b, p i b)*(∑ a, p a j)))
∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1/2 ∧
 ∀ d ε : ℝ, 0 < d → d < δ → 0 < ε → ε < δ →
 let B := d^3/48 + d*ε/2 * Real.log (1/ε)
 let R := A*(d*ε+d^5)
 (∀ m n : ℕ, ∀ K L, ok m K → ok n L →
    |info m n K L ε d - info m n K L ε (-d)| ≤ B+R) ∧
 (∃ K L, ok 3 K ∧ ok 3 L ∧
     B-R ≤ |info 3 3 K L ε d - info 3 3 K L ε (-d)|)) := by
  refine ⟨12, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d ε hd0 hd1 hε0 hε1
  have hεhalf : ε < 1 / 2 := by linarith
  have hdhalf : d ≤ 1 / 2 := by linarith
  have hd_lt1 : d < 1 := by linarith
  have hd3_le_d : d ^ 3 ≤ d := by nlinarith [sq_nonneg d]
  have hLnn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  constructor
  · intro m n K L hK hL
    let u0 := fun i => (K false true i + K false false i) / 2
    let a0 := fun i => (K false true i - K false false i) / 2
    let u1 := fun i => (K true true i + K true false i) / 2
    let a1 := fun i => (K true true i - K true false i) / 2
    let v0 := fun j => (L false true j + L false false j) / 2
    let b0 := fun j => (L false true j - L false false j) / 2
    let v1 := fun j => (L true true j + L true false j) / 2
    let b1 := fun j => (L true true j - L true false j) / 2
    have ⟨hu0, hu0s, ha0, ha0s⟩ := kernel_stats K hK false
    have ⟨hu1, hu1s, ha1, ha1s⟩ := kernel_stats K hK true
    have ⟨hv0, hv0s, hb0, hb0s⟩ := kernel_stats L hL false
    have ⟨hv1, hv1s, hb1, hb1s⟩ := kernel_stats L hL true
    let M : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)
    let D : Fin m → Fin n → ℝ := fun i j => (1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)
    have hpeq : ∀ r i j,
        (∑ h : Bool, (if h then ε else 1 - ε) *
          (∑ x : Bool, ∑ y : Bool,
            (1 + r * (if x then (1 : ℝ) else -1) * (if y then (1 : ℝ) else -1)) / 4 *
              K h x i * L h y j)) = M i j + r * D i j := by
      intro r i j
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, M, D, u0, a0, u1, a1, v0, b0, v1, b1]
      have ht := pair_sum_eq r (K true true i) (K true false i) (K false true i) (K false false i)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at *
      ring
    have hdiff_eq := info_diff_eq_sum u0 a0 u1 a1 v0 b0 v1 b1 ε d hε0 hεhalf hd0 hdhalf
      hu0 ha0 ha0s hu1 ha1 ha1s hv0 hb0 hb0s hv1 hb1 hb1s
    have happrox := info_approx u0 a0 u1 a1 v0 b0 v1 b1 ε d hε0 hεhalf hd0 hdhalf
      hu0 hu0s ha0 ha0s hu1 hu1s ha1 ha1s hv0 hv0s hb0 hb0s hv1 hv1s hb1 hb1s
    have hlin0 := upper_lin_h0 u0 a0 v0 b0 u1 v1 ε hε0 hεhalf hu0 ha0 ha0s hv0 hb0 hb0s
      hu1 hu1s hv1 hv1s
    have hlin1 := upper_lin_h1 u0 v0 u1 a1 v1 b1 ε hε0 hεhalf hu0 hu0s hv0 hv0s
      hu1 hu1s ha1 ha1s hv1 hv1s hb1 hb1s
    have hcub_u := abs_sum_cubic_le u0 a0 hu0 hu0s ha0 ha0s
    have hcub_v := abs_sum_cubic_le v0 b0 hv0 hv0s hb0 hb0s
    have hlin_tot : |2 * d * ∑ i, ∑ j, D i j * Real.log (M i j)| ≤
        d * ε / 2 * Real.log (1 / ε) + 8 * d * ε := by
      have hsplit : ∑ i, ∑ j, D i j * Real.log (M i j) =
          (1 - ε) * (∑ i, ∑ j, a0 i * b0 j * Real.log (M i j)) +
          ε * (∑ i, ∑ j, a1 i * b1 j * Real.log (M i j)) := by
        simp only [D, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, abs_mul, abs_of_pos (by linarith : 0 < 2 * d)]
      have habs := abs_add_le
        ((1 - ε) * ∑ i, ∑ j, a0 i * b0 j * Real.log (M i j))
        (ε * ∑ i, ∑ j, a1 i * b1 j * Real.log (M i j))
      have hterm2 : |ε * ∑ i, ∑ j, a1 i * b1 j * Real.log (M i j)| =
          ε * |∑ i, ∑ j, a1 i * b1 j * Real.log (M i j)| := by
        rw [abs_mul, abs_of_pos hε0]
      have h2 : ε * |∑ i, ∑ j, a1 i * b1 j * Real.log (M i j)| ≤
          ε * (Real.log (1 / ε) / 4 + 3) := mul_le_mul_of_nonneg_left hlin1 hε0.le
      rw [hterm2] at habs
      nlinarith
    have hcub_tot : |d ^ 3 / 3 * (1 - ε) *
        ((∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2) *
          (∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2))| ≤ d ^ 3 / 48 := by
      have hcpos : 0 < d ^ 3 / 3 * (1 - ε) :=
        mul_pos (div_pos (pow_pos hd0 3) (by norm_num)) (by linarith)
      rw [abs_mul, abs_of_pos hcpos, abs_mul]
      have hprod : |∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2| *
          |∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2| ≤ 1 / 16 := by
        nlinarith [abs_nonneg (∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2),
          abs_nonneg (∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2)]
      calc d ^ 3 / 3 * (1 - ε) *
              (|∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2| *
                |∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2|)
          ≤ d ^ 3 / 3 * 1 * (1 / 16) := by
              refine mul_le_mul ?_ hprod (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (by linarith) (div_pos (pow_pos hd0 3) (by norm_num)).le
        _ = d ^ 3 / 48 := by ring
    dsimp only
    simp_rw [hpeq]
    rw [hdiff_eq]
    set S := ∑ i, ∑ j, ((M i j + d * D i j) * Real.log (M i j + d * D i j) -
      (M i j - d * D i j) * Real.log (M i j - d * D i j))
    set Lin := 2 * d * ∑ i, ∑ j, D i j * Real.log (M i j)
    set Cub := d ^ 3 / 3 * (1 - ε) *
      ((∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2) *
        (∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2))
    have htri1 := abs_sub_le S (Lin - Cub) 0
    simp only [sub_zero] at htri1
    have htri2 := abs_sub Lin Cub
    have hd3e : d ^ 3 * ε ≤ d * ε := mul_le_mul_of_nonneg_right hd3_le_d hε0.le
    nlinarith [pow_pos hd0 5]
  · refine ⟨witK, witL, witK_ok, witL_ok, ?_⟩
    let u0 := fun i => (witK false true i + witK false false i) / 2
    let a0 := fun i => (witK false true i - witK false false i) / 2
    let u1 := fun i => (witK true true i + witK true false i) / 2
    let a1 := fun i => (witK true true i - witK true false i) / 2
    let v0 := fun j => (witL false true j + witL false false j) / 2
    let b0 := fun j => (witL false true j - witL false false j) / 2
    let v1 := fun j => (witL true true j + witL true false j) / 2
    let b1 := fun j => (witL true true j - witL true false j) / 2
    have ⟨hu0, hu0s, ha0, ha0s⟩ := kernel_stats witK witK_ok false
    have ⟨hu1, hu1s, ha1, ha1s⟩ := kernel_stats witK witK_ok true
    have ⟨hv0, hv0s, hb0, hb0s⟩ := kernel_stats witL witL_ok false
    have ⟨hv1, hv1s, hb1, hb1s⟩ := kernel_stats witL witL_ok true
    let M : Fin 3 → Fin 3 → ℝ := fun i j => (1 - ε) * (u0 i * v0 j) + ε * (u1 i * v1 j)
    let D : Fin 3 → Fin 3 → ℝ := fun i j => (1 - ε) * (a0 i * b0 j) + ε * (a1 i * b1 j)
    have hpeq : ∀ r i j,
        (∑ h : Bool, (if h then ε else 1 - ε) *
          (∑ x : Bool, ∑ y : Bool,
            (1 + r * (if x then (1 : ℝ) else -1) * (if y then (1 : ℝ) else -1)) / 4 *
              witK h x i * witL h y j)) = M i j + r * D i j := by
      intro r i j
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, M, D,
        u0, a0, u1, a1, v0, b0, v1, b1]
      ring
    have hdiff_eq := info_diff_eq_sum u0 a0 u1 a1 v0 b0 v1 b1 ε d hε0 hεhalf hd0 hdhalf
      hu0 ha0 ha0s hu1 ha1 ha1s hv0 hb0 hb0s hv1 hb1 hb1s
    have happrox := info_approx u0 a0 u1 a1 v0 b0 v1 b1 ε d hε0 hεhalf hd0 hdhalf
      hu0 hu0s ha0 ha0s hu1 hu1s ha1 ha1s hv0 hv0s hb0 hb0s hv1 hv1s hb1 hb1s
    have hC0 : (∑ i, if u0 i = 0 then (0 : ℝ) else (a0 i) ^ 3 / (u0 i) ^ 2) *
        (∑ j, if v0 j = 0 then (0 : ℝ) else (b0 j) ^ 3 / (v0 j) ^ 2) = 1 / 16 := by
      simp only [Fin.sum_univ_three, u0, a0, v0, b0, witK, witL]
      norm_num
    have hM00_eq : M 0 0 = (1 - ε) * (4 / 9) + ε / 4 := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM00_pos : 0 < M 0 0 := by rw [hM00_eq]; linarith
    have hM01_eq : M 0 1 = (1 - ε) * (2 / 9) := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM10_eq : M 1 0 = (1 - ε) * (2 / 9) := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM11_eq : M 1 1 = (1 - ε) * (1 / 9) := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM02_eq : M 0 2 = ε / 4 := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM20_eq : M 2 0 = ε / 4 := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hM22_eq : M 2 2 = ε / 4 := by
      simp only [M, u0, u1, v0, v1, witK, witL]; ring
    have hlin_sum : ∑ i : Fin 3, ∑ j : Fin 3, D i j * Real.log (M i j) =
        (1 - ε) / 9 * (Real.log (M 0 0) - Real.log ((1 - ε) * (4 / 9))) +
        ε / 4 * (Real.log (ε / 4) - Real.log (M 0 0)) := by
      have h1e : 0 < 1 - ε := by linarith
      have hDvals :
          D 0 0 = (1 - ε) / 9 - ε / 4 ∧ D 0 1 = -(1 - ε) / 9 ∧ D 0 2 = ε / 4 ∧
          D 1 0 = -(1 - ε) / 9 ∧ D 1 1 = (1 - ε) / 9 ∧ D 1 2 = 0 ∧
          D 2 0 = ε / 4 ∧ D 2 1 = 0 ∧ D 2 2 = -ε / 4 := by
        simp only [D, a0, a1, b0, b1, witK, witL]
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hlog_cancel :
          Real.log ((1 - ε) * (4 / 9)) + Real.log ((1 - ε) * (1 / 9)) -
          Real.log ((1 - ε) * (2 / 9)) - Real.log ((1 - ε) * (2 / 9)) = 0 := by
        have hsum1 : Real.log ((1 - ε) * (4 / 9)) + Real.log ((1 - ε) * (1 / 9)) =
            Real.log (((1 - ε) * (4 / 9)) * ((1 - ε) * (1 / 9))) :=
          (Real.log_mul (by positivity) (by positivity)).symm
        have hsum2 : Real.log ((1 - ε) * (2 / 9)) + Real.log ((1 - ε) * (2 / 9)) =
            Real.log (((1 - ε) * (2 / 9)) * ((1 - ε) * (2 / 9))) :=
          (Real.log_mul (by positivity) (by positivity)).symm
        have hprod : ((1 - ε) * (4 / 9)) * ((1 - ε) * (1 / 9)) =
            ((1 - ε) * (2 / 9)) * ((1 - ε) * (2 / 9)) := by ring
        linarith [congrArg Real.log hprod]
      simp only [Fin.sum_univ_three, hDvals.1, hDvals.2.1, hDvals.2.2.1, hDvals.2.2.2.1,
        hDvals.2.2.2.2.1, hDvals.2.2.2.2.2.1, hDvals.2.2.2.2.2.2.1, hDvals.2.2.2.2.2.2.2.1,
        hDvals.2.2.2.2.2.2.2.2, hM01_eq, hM10_eq, hM11_eq, hM02_eq, hM20_eq, hM22_eq, zero_mul]
      linear_combination (1 - ε) / 9 * hlog_cancel
    have hlin_ub : 2 * d * ∑ i : Fin 3, ∑ j : Fin 3, D i j * Real.log (M i j) ≤
        -(d * ε / 2 * Real.log (1 / ε)) + d * ε / 8 := by
      rw [hlin_sum]
      have hstep := wit_lin_step ε (M 0 0) hε0 hε1 hM00_eq
      calc 2 * d * ((1 - ε) / 9 * (Real.log (M 0 0) - Real.log ((1 - ε) * (4 / 9))) +
              ε / 4 * (Real.log (ε / 4) - Real.log (M 0 0)))
          ≤ 2 * d * (ε / 16 - ε / 4 * Real.log (1 / ε)) :=
              mul_le_mul_of_nonneg_left hstep (by linarith only [hd0])
        _ = -(d * ε / 2 * Real.log (1 / ε)) + d * ε / 8 := by ring
    dsimp only
    simp_rw [hpeq]
    rw [hdiff_eq]
    rw [hC0] at happrox
    exact arith_lb _ _ (Real.log (1 / ε)) d ε hd0 hd3_le_d hε0 happrox hlin_ub
