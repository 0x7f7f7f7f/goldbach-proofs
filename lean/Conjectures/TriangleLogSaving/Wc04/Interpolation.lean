import Mathlib

/-!
# A large value on a short circular arc

A holomorphic function with controlled growth in the disk cannot be exponentially
small on a short arc outside finitely many small disks. A polynomial weight
cancels the growth at the two corners of a lens. Rational functions control
the contributions of the arc and the exceptional disks separately.
-/

noncomputable section

namespace ArcPeak

open scoped ComplexConjugate

variable {z e : ℂ} {t h u L : ℝ}

/-- A rational function with its pole just outside the unit disk. -/
private def P (t : ℝ) (z : ℂ) : ℂ := t / (↑(1 + t : ℝ) - z)

private lemma den_le (ht : 0 < t) (hz : ‖z‖ ≤ 1) :
    t ≤ ‖(↑(1 + t : ℝ) : ℂ) - z‖ := by
  have H := norm_sub_norm_le (↑(1 + t : ℝ) : ℂ) z
  rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + t)] at H
  linarith

private lemma norm_P_le (ht : 0 < t) (hz : ‖z‖ ≤ 1) : ‖P t z‖ ≤ 1 := by
  have hd := den_le ht hz
  rw [P, norm_div, Complex.norm_of_nonneg ht.le, div_le_iff₀ (ht.trans_le hd), one_mul]
  exact hd

private lemma re_P (t : ℝ) (z : ℂ) :
    (P t z).re = t * (1 + t - z.re) / ‖(↑(1 + t : ℝ) : ℂ) - z‖ ^ 2 := by
  simp [P, Complex.div_re, Complex.normSq_eq_norm_sq]

private lemma re_P_nonneg (ht : 0 < t) (hz : ‖z‖ ≤ 1) : 0 ≤ (P t z).re := by
  rw [re_P]
  have h : 0 ≤ 1 + t - z.re := by linarith [Complex.re_le_norm z]
  positivity

private lemma den_sq (t : ℝ) (z : ℂ) :
    ‖(↑(1 + t : ℝ) : ℂ) - z‖ ^ 2 =
      ‖1 - z‖ ^ 2 + 2 * t * (1 - z.re) + t ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

private lemma re_P_cell (ht : 0 < t) (hz : ‖z‖ ≤ 1) (hc : ‖1 - z‖ ≤ t) :
    1 / 2 ≤ (P t z).re := by
  have hd := ht.trans_le (den_le ht hz)
  rw [re_P, le_div_iff₀ (sq_pos_of_pos hd), den_sq]
  nlinarith [sq_le_sq₀ (norm_nonneg (1 - z)) ht.le |>.mpr hc]

private lemma re_P_center (ht : 0 < t) (he : ‖e‖ = 1) :
    (P t (1 / 4 * conj e)).re ≤ 4 * t / 3 := by
  have hd := norm_sub_norm_le (↑(1 + t : ℝ) : ℂ) (1 / 4 * conj e)
  rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + t)] at hd
  have hm : ‖1 / 4 * conj e‖ = 1 / 4 := by simp [he]
  rw [hm] at hd
  refine (Complex.re_le_norm _).trans ?_
  rw [P, norm_div, Complex.norm_of_nonneg ht.le, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hd ht.le]

/-- The real part of the peak is nonpositive on the inner boundary of the lens. -/
private def peak (t : ℝ) (z : ℂ) : ℂ :=
  P t z + 2 * P t z ^ 2 - ↑(3 * t / 4 : ℝ)

private lemma peak_upper (ht : 0 < t) (hz : ‖z‖ ≤ 1) : (peak t z).re ≤ 3 := by
  have hp := norm_P_le ht hz
  have hs := Complex.re_le_norm (P t z ^ 2)
  rw [norm_pow] at hs
  have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hp
  simp only [peak, Complex.sub_re, Complex.add_re, two_mul, Complex.ofReal_re]
  linarith [Complex.re_le_norm (P t z)]

private lemma peak_center (ht : 0 < t) (ht' : t ≤ 1 / 60) :
    t / 2 ≤ (peak t (1 / 4)).re := by
  have he : P t (1 / 4) = ↑(t / (3 / 4 + t) : ℝ) := by
    unfold P
    push_cast
    congr 1
    ring
  have hb : 5 * t / 4 ≤ t / (3 / 4 + t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [peak, he, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.add_re, two_mul, Complex.ofReal_re]
  linarith [sq_nonneg (t / (3 / 4 + t))]

private lemma peak_algebra {d q : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 60)
    (hd : 0 ≤ d) (hdq : 3 * d ≤ 2 * q) (hq : 9 * t ^ 2 ≤ q) :
    t * (d + t) / q + 2 * (2 * (t * (d + t) / q) ^ 2 - t ^ 2 / q) ≤ 3 * t / 4 := by
  have hp : 0 < q := by nlinarith
  have hd2 : d ^ 2 ≤ 4 / 9 * q ^ 2 := by
    nlinarith [(sq_le_sq₀ (by positivity) (by positivity)).mpr hdq]
  have h1 : (d + t) ^ 2 ≤ 8 / 9 * q ^ 2 + 2 / 9 * q := by
    nlinarith [sq_nonneg (d - t)]
  have h2 : (d - t) * q + 4 * t * (d + t) ^ 2 ≤ 3 / 4 * q ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left h1 ht.le, mul_le_mul_of_nonneg_right hdq hp.le,
      mul_le_mul_of_nonneg_right ht' (sq_nonneg q), mul_nonneg ht.le hp.le, sq_nonneg q]
  field_simp
  linarith only [h2]

private lemma re_sq (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
  rw [pow_two z, Complex.mul_re]
  linarith [Complex.sq_norm_sub_sq_re z]

private lemma peak_side (ht : 0 < t) (ht' : t ≤ 1 / 60) (hz : ‖z‖ ≤ 1)
    (hs : 2 * (1 - z.re) = (3 * t) ^ 2 + 4 * (1 - ‖z‖ ^ 2)) :
    (peak t z).re ≤ 0 := by
  have hd : 0 ≤ 1 - z.re := by linarith [Complex.re_le_norm z]
  have h1 : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) - (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have h2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hz
  have h3 := den_sq t z
  have h4 := mul_nonneg ht.le hd
  have h := peak_algebra (q := ‖(↑(1 + t : ℝ) : ℂ) - z‖ ^ 2) ht ht' hd
    (by linarith [sq_nonneg t]) (by linarith)
  simp only [peak, Complex.sub_re, Complex.add_re, two_mul, Complex.ofReal_re, re_sq,
    re_P, sub_nonpos]
  rw [show 1 + t - z.re = 1 - z.re + t by ring,
    show ‖P t z‖ = t / ‖(↑(1 + t : ℝ) : ℂ) - z‖ by
      rw [P, norm_div, Complex.norm_of_nonneg ht.le], div_pow t]
  linarith only [h]

/-- The weight vanishes where the two boundary circles meet. -/
private def W (u : ℝ) (z : ℂ) : ℂ := (1 - z) ^ 2 + (u : ℂ) ^ 2 * z

private lemma weight_id (u : ℝ) (z : ℂ) :
    W u z = ↑(1 - ‖z‖ ^ 2 : ℝ) + z * ↑(u ^ 2 - 2 * (1 - z.re) : ℝ) := by
  rw [W, show u ^ 2 - 2 * (1 - z.re) = u ^ 2 - 2 + 2 * z.re by ring]
  push_cast
  rw [← Complex.mul_conj' z, show (2 : ℂ) * z.re = z + conj z by
    simpa using (Complex.add_conj z).symm]
  ring

private lemma weight_side {r : ℂ} (hz : ‖z‖ ≤ 1)
    (hs : 2 * (1 - z.re) = u ^ 2 + 4 * (1 - ‖z‖ ^ 2))
    (hr : (1 - ‖z‖) * ‖r‖ ≤ 1) : ‖W u z * r‖ ≤ 10 := by
  have he : W u z = ↑(1 - ‖z‖ ^ 2 : ℝ) * (1 - 4 * z) := by
    rw [weight_id, hs]
    push_cast
    ring
  have hl : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw : ‖1 - 4 * z‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]
    linarith
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg hl]
  calc
    _ ≤ (1 - ‖z‖ ^ 2) * 5 * ‖r‖ := by gcongr
    _ = 5 * (1 + ‖z‖) * ((1 - ‖z‖) * ‖r‖) := by ring
    _ ≤ 5 * (1 + ‖z‖) * 1 := by gcongr
    _ ≤ 10 := by linarith

private lemma weight_cap (hu : u ≤ 1) (hz : ‖z‖ = 1)
    (hs : 2 * (1 - z.re) ≤ u ^ 2 + 4 * (1 - ‖z‖ ^ 2)) (hu0 : 0 ≤ u) :
    ‖1 - z‖ ≤ u ∧ ‖W u z‖ ≤ 1 := by
  have h1 : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
    have hk : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    linarith
  rw [hz] at hs
  have hn : 0 ≤ u ^ 2 - 2 * (1 - z.re) := by linarith
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hu0).mp (by linarith), ?_⟩
  rw [weight_id, hz, one_pow, sub_self, Complex.ofReal_zero, zero_add, norm_mul, hz,
    one_mul, Complex.norm_of_nonneg hn]
  nlinarith [sq_nonneg ‖1 - z‖]

private lemma weight_center (u : ℝ) : 9 / 16 ≤ ‖W u (1 / 4)‖ := by
  have he : W u (1 / 4) = ↑(9 / 16 + u ^ 2 / 4 : ℝ) := by
    unfold W
    push_cast
    ring
  rw [he, Complex.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg u]

private abbrev disk : Set ℂ := {z | ‖z‖ ≤ 1}

/-- Maximum modulus on the intersection of the unit disk with the disk of
center 1/4 and squared radius 9/16 + u²/4. -/
private lemma lens_bound {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disk)
    (hcap : ∀ z : ℂ, ‖z‖ = 1 → 2 * (1 - z.re) ≤ u ^ 2 + 4 * (1 - ‖z‖ ^ 2) → ‖F z‖ ≤ 10)
    (hside : ∀ z : ℂ, ‖z‖ ≤ 1 → 2 * (1 - z.re) = u ^ 2 + 4 * (1 - ‖z‖ ^ 2) → ‖F z‖ ≤ 10) :
    ‖F (1 / 4)‖ ≤ 10 := by
  let D := {z : ℂ | 2 * (1 - z.re) ≤ u ^ 2 + 4 * (1 - ‖z‖ ^ 2)}
  have hc : IsClosed disk := isClosed_le continuous_norm continuous_const
  have hd : IsClosed D := isClosed_le (by fun_prop) (by fun_prop)
  have hb : Bornology.IsBounded (disk ∩ D) := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    intro z hz
    simpa [Metric.mem_closedBall] using (show ‖z‖ ≤ 1 from hz.1)
  have hfront : ∀ z ∈ frontier (disk ∩ D), ‖F z‖ ≤ 10 := by
    intro z hz
    rcases frontier_inter_subset disk D hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [hd.closure_eq] at h2
      exact hcap z (frontier_le_subset_eq continuous_norm continuous_const h1) h2
    · rw [hc.closure_eq] at h1
      have he : 2 * (1 - z.re) = u ^ 2 + 4 * (1 - ‖z‖ ^ 2) :=
        frontier_le_subset_eq (f := fun w : ℂ => 2 * (1 - w.re))
          (g := fun w => u ^ 2 + 4 * (1 - ‖w‖ ^ 2)) (by fun_prop) (by fun_prop) h2
      exact hside z h1 he
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hb ?_ hfront ?_
  · apply DifferentiableOn.diffContOnCl
    rw [(hc.inter hd).closure_eq]
    exact hF.mono Set.inter_subset_left
  · apply subset_closure
    constructor
    · change ‖(1 / 4 : ℂ)‖ ≤ 1
      norm_num
    · change 2 * (1 - (1 / 4 : ℂ).re) ≤ u ^ 2 + 4 * (1 - ‖(1 / 4 : ℂ)‖ ^ 2)
      norm_num
      nlinarith [sq_nonneg u]

private lemma diff_P {f : ℂ → ℂ} (ht : 0 < t) (hf : DifferentiableOn ℂ f disk)
    (hf' : ∀ z ∈ disk, ‖f z‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => P t (f z)) disk := by
  unfold P
  apply DifferentiableOn.fun_div
  · fun_prop
  · fun_prop
  · exact fun z hz => norm_pos_iff.mp (ht.trans_le (den_le ht (hf' z hz)))

variable {B : Finset ℕ} {c : ℕ → ℂ}

/-- Each exceptional disk contributes a separate rational correction. -/
private def A (t h : ℝ) (B : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  peak t z - ↑(12 : ℝ) * ∑ j ∈ B, P h (z * conj (c j))

private lemma re_A (t h : ℝ) (B : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (A t h B c z).re = (peak t z).re - 12 * ∑ j ∈ B, (P h (z * conj (c j))).re := by
  rw [A, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]

private lemma diff_A (ht : 0 < t) (hh : 0 < h) (hc : ∀ j ∈ B, ‖c j‖ = 1) :
    DifferentiableOn ℂ (A t h B c) disk := by
  have hp : DifferentiableOn ℂ (P t) disk :=
    diff_P (f := fun z => z) ht (by fun_prop) (fun _ hz => hz)
  have hs : DifferentiableOn ℂ (fun z => ∑ j ∈ B, P h (z * conj (c j))) disk := by
    apply DifferentiableOn.fun_sum
    intro j hj
    refine diff_P hh (by fun_prop) ?_
    intro z hz
    simpa [hc j hj] using (show ‖z‖ ≤ 1 from hz)
  unfold A peak
  fun_prop

private lemma correction_nonneg (hh : 0 < h) (hz : ‖z‖ ≤ 1) (he : ‖e‖ = 1) :
    0 ≤ (P h (z * conj e)).re :=
  re_P_nonneg hh (by simpa [he] using hz)

private lemma re_A_le (t : ℝ) (hh : 0 < h) (hc : ∀ j ∈ B, ‖c j‖ = 1) (hz : ‖z‖ ≤ 1) :
    (A t h B c z).re ≤ (peak t z).re := by
  rw [re_A]
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j hj => correction_nonneg hh hz (hc j hj)))

private lemma re_A_cell (ht : 0 < t) (hh : 0 < h) (hc : ∀ j ∈ B, ‖c j‖ = 1)
    (hz : ‖z‖ ≤ 1) {j : ℕ} (hj : j ∈ B) (hnear : ‖z - c j‖ ≤ h) :
    (A t h B c z).re ≤ -3 := by
  have he := hc j hj
  have hcell : ‖1 - z * conj (c j)‖ ≤ h := by
    rw [show 1 - z * conj (c j) = (c j - z) * conj (c j) by
      rw [sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
      simp, norm_mul, Complex.norm_conj, he, mul_one, norm_sub_rev]
    exact hnear
  have hj' := re_P_cell hh (by simpa [he] using hz) hcell
  have hsum : (P h (z * conj (c j))).re ≤ ∑ i ∈ B, (P h (z * conj (c i))).re :=
    Finset.single_le_sum (fun i hi => correction_nonneg hh hz (hc i hi)) hj
  rw [re_A]
  linarith [peak_upper ht hz]

private lemma re_A_center (ht : 0 < t) (ht' : t ≤ 1 / 60) (hh : 0 < h)
    (hc : ∀ j ∈ B, ‖c j‖ = 1) (hB : (B.card : ℝ) * h ≤ 6 * t / 500) :
    3 * t / 10 ≤ (A t h B c (1 / 4)).re := by
  have hs : ∑ j ∈ B, (P h (1 / 4 * conj (c j))).re ≤ 4 * ((B.card : ℝ) * h) / 3 := by
    calc
      _ ≤ ∑ _j ∈ B, 4 * h / 3 := Finset.sum_le_sum fun j hj => re_P_center hh (hc j hj)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [re_A]
  linarith [peak_center ht ht']

private lemma exp_five : 32 ≤ Real.exp 5 := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact he

/-- The correction absorbs a possible large boundary value in any exceptional
disk and permits growth by a factor of at most `exp L` on the rest of the arc. -/
private lemma cap_bound {r : ℂ} (ht : 0 < t) (hh : 0 < h) (hL : 0 ≤ L)
    (hc : ∀ j ∈ B, ‖c j‖ = 1) (hz : ‖z‖ ≤ 1) (hr : ‖r‖ ≤ Real.exp L)
    (hsmall : Real.exp (-L) < ‖r‖ → ∃ j ∈ B, ‖z - c j‖ ≤ h) :
    ‖r‖ * Real.exp (L / 3 * (A t h B c z).re) ≤ 1 := by
  rcases le_or_gt ‖r‖ (Real.exp (-L)) with hs | hs
  · have ha := (re_A_le t hh hc hz).trans (peak_upper ht hz)
    have he : L / 3 * (A t h B c z).re ≤ L := by
      linarith [mul_le_mul_of_nonneg_left ha hL]
    calc
      _ ≤ Real.exp (-L) * Real.exp L := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · obtain ⟨j, hj, hj'⟩ := hsmall hs
    have ha := re_A_cell ht hh hc hz hj hj'
    have he : L / 3 * (A t h B c z).re ≤ -L := by
      linarith [mul_le_mul_of_nonneg_left ha hL]
    calc
      _ ≤ Real.exp L * Real.exp (-L) := by gcongr
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- A holomorphic function with at most geometric growth in the disk has
a large value on the unit arc of chord radius `β / 2` about `1`, even after
removing closed disks of total radii at most `β / 500` centered on the circle.
Only differentiability within the closed unit disk is needed. -/
theorem exists_large_on_arc
    {R : ℂ → ℂ} {β L h : ℝ} {B : Finset ℕ} {e : ℕ → ℂ}
    (hβ : 0 < β) (hβ' : β ≤ 1 / 10) (hL : 0 ≤ L) (hscale : 300 ≤ β * L)
    (hh : 0 < h) (hB : (B.card : ℝ) * h ≤ β / 500)
    (he : ∀ j ∈ B, ‖e j‖ = 1)
    (hR : DifferentiableOn ℂ R {z | ‖z‖ ≤ 1})
    (ha : 2 / 3 ≤ ‖R (1 / 4)‖)
    (hgeom : ∀ z : ℂ, ‖z‖ ≤ 1 → (1 - ‖z‖) * ‖R z‖ ≤ 1)
    (hmax : ∀ z : ℂ, ‖z‖ = 1 → ‖R z‖ ≤ Real.exp L) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1 - z‖ ≤ β / 2 ∧
      Real.exp (-L) < ‖R z‖ ∧ ∀ j ∈ B, h < ‖z - e j‖ := by
  let t := β / 6
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 / 60 := by unfold t; linarith
  have hu : 3 * t = β / 2 := by unfold t; ring
  let F := fun z : ℂ => W (3 * t) z * R z *
    Complex.exp (↑(L / 3 : ℝ) * A t h B e z)
  have hn (z : ℂ) :
      ‖F z‖ = ‖W (3 * t) z * R z‖ * Real.exp (L / 3 * (A t h B e z).re) := by
    unfold F
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  have hd : DifferentiableOn ℂ F disk := by
    have ha' := diff_A ht hh he
    change DifferentiableOn ℂ R disk at hR
    unfold F W
    fun_prop
  by_contra hnone
  have hcap : ∀ z : ℂ, ‖z‖ = 1 →
      2 * (1 - z.re) ≤ (3 * t) ^ 2 + 4 * (1 - ‖z‖ ^ 2) → ‖F z‖ ≤ 10 := by
    intro z hz hs
    obtain ⟨hc, hw⟩ := weight_cap (by linarith) hz hs (by positivity)
    rw [hu] at hc
    have hsmall : Real.exp (-L) < ‖R z‖ → ∃ j ∈ B, ‖z - e j‖ ≤ h := by
      intro hr
      by_contra! hfar
      exact hnone ⟨z, hz, hc, hr, hfar⟩
    have hprod := cap_bound ht hh hL he hz.le (hmax z hz) hsmall
    rw [hn, norm_mul, mul_assoc]
    exact (mul_le_mul hw hprod (by positivity) zero_le_one).trans (by norm_num)
  have hside : ∀ z : ℂ, ‖z‖ ≤ 1 →
      2 * (1 - z.re) = (3 * t) ^ 2 + 4 * (1 - ‖z‖ ^ 2) → ‖F z‖ ≤ 10 := by
    intro z hz hs
    have hva := (re_A_le t hh he hz).trans (peak_side ht ht' hz hs)
    have hex := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ L / 3 by positivity) hva)
    rw [hn]
    simpa only [mul_one] using
      mul_le_mul (weight_side hz hs (hgeom z hz)) hex (Real.exp_pos _).le (by norm_num)
  have hub := lens_bound hd hcap hside
  have hca := re_A_center ht ht' hh he (by unfold t; linarith)
  have harg : 5 ≤ L / 3 * (A t h B e (1 / 4)).re := by
    have hb : 300 ≤ 6 * t * L := by unfold t; linarith
    linarith [mul_le_mul_of_nonneg_left hca hL]
  have hx := exp_five.trans (Real.exp_le_exp.mpr harg)
  have hw := mul_le_mul (weight_center (3 * t)) ha (by norm_num) (norm_nonneg _)
  have hl := mul_le_mul hw hx (by norm_num) (by positivity)
  rw [hn, norm_mul] at hub
  linarith only [hub, hl]

end ArcPeak

end

/-! Pointwise interpolation from a window of integer samples with omissions. -/
namespace SampleGap

open Finset Polynomial
open scoped ContDiff Classical

/-- Agreement at n+1 ordered points forces agreement of nth derivatives somewhere. -/
private theorem repeated_rolle (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (P : ℝ[X]) (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (he : ∀ i, f (z i) = P.eval (z i)) :
    ∃ y, iteratedDeriv n f y = (derivative^[n] P).eval y := by
  induction n generalizing f P with
  | zero => exact ⟨z 0, by simpa using he 0⟩
  | succ n ih =>
    obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp hf
    have step (i : Fin (n+1)) :
        ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv f y = P.derivative.eval y := by
      obtain ⟨y, hy, heq⟩ := exists_deriv_eq_zero (hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
        (hf.continuous.sub P.differentiable.continuous).continuousOn
        (by simp only [Pi.sub_apply, he, sub_self])
      refine ⟨y, hy, ?_⟩
      rw [deriv_sub (hd y) P.differentiableAt, P.deriv] at heq
      exact sub_eq_zero.mp heq
    choose w hw hdf using step
    have hw' : StrictMono w := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := hij
      exact (hw i).2.trans_le ((hz.monotone hle).trans (hw j).1.le)
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih hc P.derivative w hw' hdf

/-- The real Lagrange remainder, including an evaluation at a chosen node. -/
theorem remainder {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s : Finset ℝ) (x : ℝ) :
    ∃ y, g x - (Lagrange.interpolate s id g).eval x =
      iteratedDeriv s.card g y / (s.card.factorial : ℝ) * ∏ i ∈ s, (x - i) := by
  let P := Lagrange.interpolate s id g
  let Q : ℝ[X] := Lagrange.nodal s id
  have hi : Set.InjOn (id : ℝ → ℝ) s := Set.injOn_id _
  have hp (i : ℝ) (hi' : i ∈ s) : P.eval i = g i :=
    Lagrange.eval_interpolate_at_node g hi hi'
  have hq : Q.eval x = ∏ i ∈ s, (x-i) := Lagrange.eval_nodal
  change ∃ y, g x - P.eval x = _
  by_cases hx : x ∈ s
  · refine ⟨x, ?_⟩
    rw [hp x hx, sub_self, prod_eq_zero hx (sub_self x), mul_zero]
  have hne : Q.eval x ≠ 0 := by
    rw [hq]
    exact prod_ne_zero_iff.mpr fun i hi' => sub_ne_zero.mpr fun e => hx (e.symm ▸ hi')
  let c := (g x - P.eval x) / Q.eval x
  let A := P + C c * Q
  have hA (t : ℝ) (ht : t ∈ insert x s) : g t = A.eval t := by
    rw [show A = P + C c * Q from rfl, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp ht with rfl | ht
    · rw [show c * Q.eval t = g t - P.eval t from div_mul_cancel₀ _ hne, add_sub_cancel]
    · have hQt : Q.eval t = 0 := Lagrange.eval_nodal_at_node (v := id) ht
      rw [hQt, mul_zero, add_zero, hp _ ht]
  let z := (insert x s).orderEmbOfFin (card_insert_of_notMem hx)
  obtain ⟨y, hy⟩ := repeated_rolle s.card hg A z z.strictMono
    fun j => hA _ (orderEmbOfFin_mem _ _ j)
  have hP : derivative^[s.card] P = 0 := iterate_derivative_eq_zero_of_degree_lt
    (Lagrange.degree_interpolate_lt g hi)
  have hQ : derivative^[s.card] Q = (s.card.factorial : ℝ[X]) := by
    change derivative^[s.card] (∏ i ∈ s, (X - C i)) = _
    rw [iterate_derivative_prod_X_sub_C le_rfl]
    simp
  have hfac : (s.card.factorial : ℝ) ≠ 0 := by positivity
  dsimp only [A] at hy
  rw [iterate_map_add derivative, hP, zero_add, iterate_derivative_C_mul, hQ,
    eval_mul, eval_C, eval_natCast] at hy
  refine ⟨y, ?_⟩
  rw [hy, mul_div_cancel_right₀ _ hfac, ← hq]
  exact (div_mul_cancel₀ _ hne).symm

private theorem project_deriv (l : ℂ →L[ℝ] ℝ) (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv n (l ∘ f) = l ∘ iteratedDeriv n f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp hf
    have he : deriv (l ∘ f) = l ∘ deriv f := by
      funext x
      exact (l.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', he, ih hc]

/-- Lagrange interpolation with a norm bound for complex-valued samples.
A real norming functional at x allows the exact Rolle constant. -/
theorem interpolation {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (s : Finset ℝ) (x : ℝ)
    {D : ℝ} (hd : ∀ y, ‖iteratedDeriv s.card f y‖ ≤ D) :
    ‖f x‖ ≤ (∑ i ∈ s, ‖f i‖ * (∏ j ∈ s.erase i, |x-j|) / (∏ j ∈ s.erase i, |i-j|)) +
      D / (s.card.factorial : ℝ) * ∏ i ∈ s, |x-i| := by
  obtain ⟨l, hl, hx⟩ := exists_dual_vector' ℝ (f x)
  have hop (z : ℂ) : |l z| ≤ ‖z‖ := by simpa [hl] using l.le_opNorm z
  let g := l ∘ f
  let P := Lagrange.interpolate s id g
  obtain ⟨y, hy⟩ := remainder (l.contDiff.comp hf) s x
  have hdiff : |iteratedDeriv s.card g y| ≤ D := by
    unfold g
    rw [project_deriv l _ hf]
    exact (hop _).trans (hd y)
  have hbase (i : ℝ) :
      |(Lagrange.basis s id i).eval x| =
        (∏ j ∈ s.erase i, |x-j|) / (∏ j ∈ s.erase i, |i-j|) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, id_eq, eval_prod, eval_mul, eval_C,
      eval_sub, eval_X, Finset.abs_prod, abs_mul, abs_inv, prod_mul_distrib, prod_inv_distrib]
    rw [div_eq_mul_inv, mul_comm]
  have hmain : |P.eval x| ≤
      ∑ i ∈ s, ‖f i‖ * (∏ j ∈ s.erase i, |x-j|) / (∏ j ∈ s.erase i, |i-j|) := by
    unfold P
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eval_mul, eval_C, abs_mul, mul_div_assoc, ← hbase]
    exact mul_le_mul_of_nonneg_right (hop _) (abs_nonneg _)
  have herr : |g x - P.eval x| ≤ D / (s.card.factorial : ℝ) * ∏ i ∈ s, |x-i| := by
    rw [show g x - P.eval x = _ from hy, abs_mul, abs_div, Finset.abs_prod,
      abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0:ℝ) ≤ _)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg _))
      (prod_nonneg fun _ _ => abs_nonneg _)
  have hgx : g x = ‖f x‖ := by simpa [g] using hx
  calc
    ‖f x‖ = P.eval x + (g x - P.eval x) := by rw [hgx]; ring
    _ ≤ _ := add_le_add ((le_abs_self _).trans hmain) ((le_abs_self _).trans herr)

private theorem integral_nodes {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (s : Finset ℤ) (x : ℝ)
    {D : ℝ} (hd : ∀ y, ‖iteratedDeriv s.card f y‖ ≤ D) :
    ‖f x‖ ≤ (∑ i ∈ s, ‖f i‖ * (∏ j ∈ s.erase i, |x-(j:ℝ)|) /
      (∏ j ∈ s.erase i, |(i:ℝ)-j|)) +
      D / (s.card.factorial : ℝ) * ∏ i ∈ s, |x-(i:ℝ)| := by
  let v : ℤ → ℝ := fun i => i
  have hv : Function.Injective v := Int.cast_injective
  have h := interpolation hf (s.image v) x (D := D) (by rwa [card_image_of_injective _ hv])
  simp only [sum_image hv.injOn, ← image_erase hv, prod_image hv.injOn,
    card_image_of_injective _ hv] at h
  exact h

/-- Among distinct positive integers, the initial segment minimizes the product. -/
private theorem prod_lower (s : Finset ℕ) :
    (s.card.factorial : ℝ) ≤ ∏ i ∈ s, ((i : ℝ) + 1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hc : s.card ≤ m + 1 := by
      have hsub : s ⊆ range (m+1) := fun i hi =>
        mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
      simpa using card_le_card hsub
    have he : s.card = (s.erase m).card + 1 := (card_erase_add_one hm).symm
    rw [← mul_prod_erase _ _ hm, he, Nat.factorial_succ, Nat.cast_mul]
    apply mul_le_mul _ (ih _ (erase_ssubset hm)) (by positivity) (by positivity)
    exact_mod_cast he ▸ hc

private theorem prod_upper (s : Finset ℕ) {N b : ℕ} (hs : s ⊆ range N)
    (hc : s.card = N-b) (hb : b ≤ N) :
    (∏ i ∈ s, ((i : ℝ)+1)) ≤ (N.factorial : ℝ) / b.factorial := by
  have hsize : (range N \ s).card = b := by
    rw [card_sdiff_of_subset hs, card_range, hc]
    omega
  have h := prod_lower (range N \ s)
  rw [hsize] at h
  rw [le_div_iff₀ (by positivity : (0:ℝ) < b.factorial), mul_comm]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [prod_sdiff hs, Nat.factorial_eq_prod_range_add_one]
  push_cast
  exact le_rfl

private theorem offset_prod {s : Finset ℤ} (d : ℤ → ℤ) (hd : ∀ i ∈ s, 0 < d i)
    (hin : Function.Injective d) :
    ∃ A : Finset ℕ, A.card = s.card ∧
      (∏ i ∈ s, (d i : ℝ)) = (∏ j ∈ A, ((j:ℝ)+1)) ∧
      ∀ j ∈ A, ∃ i ∈ s, (j:ℤ)+1 = d i := by
  let u (i : ℤ) := (d i - 1).toNat
  have hu (i : ℤ) (hi : i ∈ s) : (u i : ℤ) + 1 = d i := by
    have := hd i hi
    unfold u
    omega
  have hi : Set.InjOn u s := by
    intro i h j h' e
    apply hin
    rw [← hu i h, ← hu j h', e]
  refine ⟨s.image u, card_image_of_injOn hi, ?_, ?_⟩
  · rw [prod_image hi]
    refine prod_congr rfl fun i h => ?_
    exact_mod_cast (hu i h).symm
  · intro j hj
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
    exact ⟨i, hi', hu i hi'⟩

private theorem factorial_lower {s : Finset ℤ} (d : ℤ → ℤ) (hd : ∀ i ∈ s, 0 < d i)
    (hin : Function.Injective d) :
    (s.card.factorial : ℝ) ≤ ∏ i ∈ s, (d i : ℝ) := by
  obtain ⟨A, hA, he, _⟩ := offset_prod d hd hin
  rw [he, ← hA]
  exact prod_lower A

private theorem factorial_upper {s : Finset ℤ} (d : ℤ → ℤ)
    (hd : ∀ i ∈ s, 0 < d i) (hin : Function.Injective d)
    {N b : ℕ} (hb : b ≤ N) (hs : s.card = N-b) (hle : ∀ i ∈ s, d i ≤ N) :
    (∏ i ∈ s, (d i : ℝ)) ≤ (N.factorial : ℝ) / b.factorial := by
  obtain ⟨A, hA, he, hmem⟩ := offset_prod d hd hin
  rw [he]
  apply prod_upper A _ (hA.trans hs) hb
  intro j hj
  obtain ⟨i, hi, hji⟩ := hmem j hj
  have := hle i hi
  exact mem_range.mpr (by omega)

private def index (s : Finset ℤ) (i : ℤ) := (s.filter (· < i)).card

private theorem index_inj (s : Finset ℤ) : Set.InjOn (index s) s := by
  have hlt (i j : ℤ) (hi : i ∈ s) (hij : i < j) : index s i < index s j := by
    apply card_lt_card
    refine ⟨fun k hk => ?_, fun h => ?_⟩
    · obtain ⟨hk, hk'⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk, hk'.trans hij⟩
    · exact (lt_irrefl i) (mem_filter.mp (h (mem_filter.mpr ⟨hi, hij⟩))).2
  intro i hi j hj he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((hlt i j hi lt).ne he).elim
  · exact eq
  · exact ((hlt j i hj gt).ne he.symm).elim

private theorem index_lt {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : index s i < s.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => (lt_irrefl i) (mem_filter.mp (h hi)).2⟩

/-- Integer spacing gives a factorial for the nodes on each side of i. -/
private theorem denominator {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    ((s.card-1).factorial : ℝ) ≤
      ((s.card-1).choose (index s i) : ℝ) * (∏ j ∈ s.erase i, |(i:ℝ)-j|) := by
  let L := (s.erase i).filter (· < i)
  let R := (s.erase i).filter (fun j => ¬ j < i)
  have hL : L.card = index s i := by
    unfold L index
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  have hsum : L.card + R.card = s.card - 1 :=
    (card_filter_add_card_filter_not (s := s.erase i) (· < i)).trans (card_erase_of_mem hi)
  have hleft : (L.card.factorial : ℝ) ≤ ∏ j ∈ L, |(i:ℝ)-j| := by
    have h (j) (hj : j ∈ L) : 0 < i - j := sub_pos.mpr (mem_filter.mp hj).2
    refine (factorial_lower (fun j => i-j) h (by intro x y he; dsimp at he; omega)).trans_eq ?_
    apply prod_congr rfl
    intro j hj
    rw [← Int.cast_sub, abs_of_pos (by exact_mod_cast h j hj)]
  have hright : (R.card.factorial : ℝ) ≤ ∏ j ∈ R, |(i:ℝ)-j| := by
    have h (j) (hj : j ∈ R) : 0 < j - i := by
      obtain ⟨hj', hle⟩ := mem_filter.mp hj
      have := (mem_erase.mp hj').1
      omega
    refine (factorial_lower (fun j => j-i) h (by intro x y he; dsimp at he; omega)).trans_eq ?_
    apply prod_congr rfl
    intro j hj
    rw [abs_sub_comm, ← Int.cast_sub, abs_of_pos (by exact_mod_cast h j hj)]
  have hprod : (L.card.factorial : ℝ) * R.card.factorial ≤ ∏ j ∈ s.erase i, |(i:ℝ)-j| := by
    rw [← prod_filter_mul_prod_filter_not (s.erase i) (· < i)]
    exact mul_le_mul hleft hright (by positivity) (by positivity)
  rw [← hsum, ← hL]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity))
  rw [← mul_assoc]
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right L.card R.card)
  rw [Nat.add_sub_cancel_left] at hc
  exact_mod_cast hc.symm.le

/-- The sum of reciprocal interpolation denominators for 2r distinct integers. -/
theorem reciprocal_sum (s : Finset ℤ) {r : ℕ} (hr : 0 < r) (hs : s.card = 2*r) :
    (∑ i ∈ s, (∏ j ∈ s.erase i, |(i:ℝ)-j|)⁻¹) ≤ (r:ℝ)*4^r / (2*r).factorial := by
  let n := s.card-1
  have hn : n+1 = 2*r := by unfold n; omega
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hsub : s.image (index s) ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [mem_range, hn, ← hs]
    exact index_lt hi
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (n.choose j : ℝ))
    hsub (by intros; positivity)
  rw [sum_image (index_inj s), ← Nat.cast_sum, ← Nat.cast_sum, Nat.sum_range_choose] at hsum
  push_cast at hsum
  calc
    _ ≤ ∑ i ∈ s, (n.choose (index s i) : ℝ) / n.factorial := by
      refine sum_le_sum fun i hi => ?_
      have hp : 0 < (∏ j ∈ s.erase i, |(i:ℝ)-j|) := by
        refine prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr ?_)
        exact_mod_cast (mem_erase.mp hj).1.symm
      rw [← one_div, div_le_div_iff₀ hp hfac, one_mul]
      exact denominator hi
    _ ≤ 2^n / (n.factorial : ℝ) := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hsum hfac.le
    _ = _ := by
      have hpow : (2:ℝ)^n * 2 = 4^r := by
        rw [← pow_succ, hn, pow_mul]
        norm_num
      have hreal : (n:ℝ)+1 = 2*(r:ℝ) := by exact_mod_cast hn
      rw [← hn, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hreal, ← hpow]
      field_simp

/-- A product with each distance truncated below at one controls both the
interpolation error and every numerator with a single distance omitted. -/
theorem selected {f : ℝ → ℂ} {s : Finset ℤ} {x ε D B : ℝ} {r : ℕ}
    (hr : 0 < r) (hc : s.card = 2*r) (hε : 0 ≤ ε) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ y, ‖iteratedDeriv (2*r) f y‖ ≤ D) (hs : ∀ i ∈ s, ‖f i‖ ≤ ε)
    (hb : (∏ i ∈ s, max 1 |x - (i:ℝ)|) ≤ B) :
    ‖f x‖ ≤ B / (2*r).factorial * (D + r * 4^r * ε) := by
  have hD := (norm_nonneg _).trans (hd x)
  have hdist (t : Finset ℤ) (ht : t ⊆ s) : (∏ i ∈ t, |x-(i:ℝ)|) ≤ B := by
    exact le_trans (prod_mono_of_subset_of_one_le₀ ht (fun _ _ => abs_nonneg _)
      (fun _ _ => le_max_right _ _) (fun _ _ _ => le_max_left _ _)) hb
  have hB : 0 ≤ B := (prod_nonneg fun _ _ => abs_nonneg _).trans (hdist s Subset.rfl)
  have h := integral_nodes hf s x (D := D) (by rwa [hc])
  rw [hc] at h
  refine h.trans ?_
  calc
    _ ≤ ε * B * (∑ i ∈ s, (∏ j ∈ s.erase i, |(i:ℝ)-j|)⁻¹) +
        D / (2*r).factorial * B := by
      rw [mul_sum]
      refine add_le_add (sum_le_sum fun i hi => ?_)
        (mul_le_mul_of_nonneg_left (hdist s Subset.rfl) (by positivity))
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hs i hi) (hdist _ (erase_subset _ _)) (by positivity) hε
    _ ≤ ε * B * ((r:ℝ)*4^r / (2*r).factorial) + D / (2*r).factorial * B := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (reciprocal_sum s hr hc) (by positivity)) _
    _ = _ := by ring

/-- N consecutive integer nodes on each side of the cut immediately after floor x. -/
noncomputable def window (x : ℝ) (N : ℕ) : Finset ℤ :=
  Ico (⌊x⌋ + 1 - (N:ℤ)) (⌊x⌋ + 1 + (N:ℤ))

private theorem left_product {N b : ℕ} {x : ℝ} {s : Finset ℤ}
    (hb : b ≤ N) (hc : s.card = N-b)
    (hs : s ⊆ Ico (⌊x⌋ + 1 - (N:ℤ)) (⌊x⌋ + 1)) :
    (∏ i ∈ s, max 1 |x-(i:ℝ)|) ≤ (N.factorial : ℝ) / b.factorial := by
  let d (i : ℤ) := ⌊x⌋ + 1 - i
  have h (i : ℤ) (hi : i ∈ s) : 0 < d i ∧ d i ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hs hi)
    unfold d
    omega
  refine le_trans ?_ (factorial_upper d (fun i hi => (h i hi).1)
    (by intro i j he; unfold d at he; omega) hb hc (fun i hi => (h i hi).2))
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => max_le ?_ ?_
  · exact_mod_cast (show 1 ≤ d i from (h i hi).1)
  · have h₁ : i ≤ ⌊x⌋ := by have := (mem_Ico.mp (hs hi)).2; omega
    have h₂ : (i:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast h₁
    rw [abs_of_nonneg (sub_nonneg.mpr (h₂.trans (Int.floor_le x)))]
    unfold d
    push_cast
    exact sub_le_sub_right (Int.lt_floor_add_one x).le _

private theorem right_product {N b : ℕ} {x : ℝ} {s : Finset ℤ}
    (hb : b ≤ N) (hc : s.card = N-b)
    (hs : s ⊆ Ico (⌊x⌋ + 1) (⌊x⌋ + 1 + (N:ℤ))) :
    (∏ i ∈ s, max 1 |x-(i:ℝ)|) ≤ (N.factorial : ℝ) / b.factorial := by
  let d (i : ℤ) := i - ⌊x⌋
  have h (i : ℤ) (hi : i ∈ s) : 0 < d i ∧ d i ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hs hi)
    unfold d
    omega
  refine le_trans ?_ (factorial_upper d (fun i hi => (h i hi).1)
    (by intro i j he; unfold d at he; omega) hb hc (fun i hi => (h i hi).2))
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => max_le ?_ ?_
  · exact_mod_cast (show 1 ≤ d i from (h i hi).1)
  · have h₁ : (⌊x⌋:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Ico.mp (hs hi)).1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((Int.lt_floor_add_one x).le.trans h₁))]
    unfold d
    push_cast
    exact sub_le_sub_left (Int.floor_le x) _

private theorem small_nodes {f : ℝ → ℂ} {x ε : ℝ} {N b : ℕ}
    (hs : ((window x N).filter (fun i : ℤ => ε < ‖f i‖)).card ≤ b)
    (t : Finset ℤ) (ht : t ⊆ window x N) (hc : t.card = N) :
    ∃ s ⊆ t, s.card = N-b ∧ ∀ i ∈ s, ‖f i‖ ≤ ε := by
  let bad (i : ℤ) := ε < ‖f i‖
  have upper : (t.filter bad).card ≤ b :=
    (card_le_card (filter_subset_filter bad ht)).trans hs
  have lower : N - b ≤ (t.filter (fun i => ¬ bad i)).card := by
    have := card_filter_add_card_filter_not (s := t) bad
    omega
  obtain ⟨s, hst, hsc⟩ := exists_subset_card_eq lower
  exact ⟨s, hst.trans (filter_subset _ _), hsc, fun i hi => le_of_not_gt (mem_filter.mp (hst hi)).2⟩

/-- At most b samples in the full window exceed ε. Select N-b small nodes
on either side and interpolate using the derivative of order 2(N-b). -/
theorem pointwise {f : ℝ → ℂ} {N b : ℕ} {x ε D : ℝ} (hb : b < N) (hε : 0 ≤ ε)
    (hf : ContDiff ℝ ∞ f) (hd : ∀ y, ‖iteratedDeriv (2*(N-b)) f y‖ ≤ D)
    (hs : ((window x N).filter (fun i : ℤ => ε < ‖f i‖)).card ≤ b) :
    let r := N-b
    ‖f x‖ ≤ ((N.factorial : ℝ) / b.factorial)^2 / (2*r).factorial *
      (D + r * 4^r * ε) := by
  let L := Ico (⌊x⌋ + 1 - (N:ℤ)) (⌊x⌋ + 1)
  let R := Ico (⌊x⌋ + 1) (⌊x⌋ + 1 + (N:ℤ))
  have left : L ⊆ window x N := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨h₁, by omega⟩
  have right : R ⊆ window x N := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega, h₂⟩
  obtain ⟨s, hL, cs, hs'⟩ := small_nodes hs L left (by unfold L; rw [Int.card_Ico]; omega)
  obtain ⟨t, hR, ct, ht'⟩ := small_nodes hs R right (by unfold R; rw [Int.card_Ico]; omega)
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    exact fun i hi hi' => (mem_Ico.mp (hL hi)).2.not_ge (mem_Ico.mp (hR hi')).1
  have hcard : (s ∪ t).card = 2*(N-b) := by
    rw [card_union_of_disjoint hst, cs, ct, two_mul]
  refine selected (Nat.sub_pos_of_lt hb) hcard hε hf hd ?_ ?_
  · exact fun i hi => (mem_union.mp hi).elim (hs' i) (ht' i)
  · rw [prod_union hst, sq]
    exact mul_le_mul (left_product hb.le cs hL) (right_product hb.le ct hR)
      (by positivity) (by positivity)

private theorem factorial_factor {N b : ℕ} (hb : b ≤ N) :
    let r := N-b
    ((N.factorial:ℝ) / b.factorial)^2 / (2*r).factorial * 4^r ≤
      (2*(r:ℝ)+1) * (N.choose b : ℝ)^2 := by
  intro r
  have hN : (N.factorial:ℝ) / b.factorial = (N.choose b : ℝ) * r.factorial := by
    rw [div_eq_iff (by positivity : (b.factorial:ℝ) ≠ 0), mul_right_comm]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hb).symm
  have hmid : ((2*r).choose r : ℝ) * r.factorial * r.factorial = (2*r).factorial := by
    rw [two_mul]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r r
  have hcb : (4:ℝ)^r ≤ (2*(r:ℝ)+1) * (2*r).choose r := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom r
  rw [hN, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < (2*r).factorial)]
  refine le_trans (mul_le_mul_of_nonneg_left hcb (by positivity)) ?_
  rw [← hmid]
  exact le_of_eq (by ring)

/-- For a derivative bound A c^(2r), spacing replaces c by c/2 at the
cost of a squared binomial factor for the omissions. -/
theorem pointwise_binomial {f : ℝ → ℂ} {N b : ℕ} {x ε A c : ℝ}
    (hb : b < N) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ y, ‖iteratedDeriv (2*(N-b)) f y‖ ≤ A * c^(2*(N-b)))
    (hs : ((window x N).filter (fun i : ℤ => ε < ‖f i‖)).card ≤ b) :
    let r := N-b
    ‖f x‖ ≤ (2*(r:ℝ)+1) * (N.choose b : ℝ)^2 * (A * (c/2)^(2*r) + r*ε) := by
  intro r
  have hpos : 0 ≤ A * (c/2)^(2*r) + r*ε := by
    rw [pow_mul]
    positivity
  refine (pointwise hb hε hf hd hs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factorial_factor hb.le) hpos)
  have hpow : (c / 2)^(2*r) = c^(2*r) / 4^r := by
    rw [div_pow, pow_mul (2:ℝ)]
    norm_num
  change ((N.factorial:ℝ) / b.factorial)^2 / (2*r).factorial * (A*c^(2*r) + r * 4^r * ε) ≤ _
  rw [hpow, mul_assoc _ ((4:ℝ)^r) (A * (c^(2*r) / 4^r) + r*ε)]
  apply le_of_eq
  congr 1
  field_simp

end SampleGap

/-!
# From a large value on a short arc to many integer samples

The centered block is divided into unit intervals. Double counting bounds
the number of intervals with too many omissions for pointwise interpolation.
Small disks centered on the arc cover these exceptional intervals.
-/

namespace ArcCells

open Finset
open scoped ContDiff

variable {a M N b j : ℕ} {n β x : ℝ} {f : ℝ → ℂ}

/-- Cells whose windows contain more than the permitted number of marked nodes. -/
private def exceptional (J T : Finset ℕ) (N b : ℕ) : Finset ℕ :=
  J.filter fun j => b < (T.filter fun k => j < k + N ∧ k ≤ j + N).card

private lemma exceptional_card (J T : Finset ℕ) (hb : b = N / 1000) :
    (exceptional J T N b).card ≤ 2000 * T.card := by
  have h : (exceptional J T N b).card * (b + 1) ≤ T.card * (2 * N) := by
    apply card_mul_le_card_mul (fun j k : ℕ => j < k + N ∧ k ≤ j + N)
    · intro j hj
      exact (mem_filter.mp hj).2
    · intro k _
      refine (card_le_card (t := Ico (k - N) (k + N)) ?_).trans ?_
      · intro j hj
        obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
        exact mem_Ico.mpr ⟨by omega, hj₁⟩
      · rw [Nat.card_Ico]
        omega
  apply le_of_mul_le_mul_right _ (Nat.succ_pos b)
  calc
    _ ≤ T.card * (2 * N) := h
    _ ≤ T.card * (2 * (1000 * (b + 1))) := by gcongr; omega
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

/-- In a trimmed cell, every marked integer in the two-sided window is a
marked natural number in the block. -/
private lemma window_count {ε : ℝ} (hj : ⌊x⌋ = (j : ℤ)) (hlo : a + N ≤ j)
    (hhi : j + N < a + M) :
    ((SampleGap.window x N).filter fun i : ℤ => ε < ‖f i‖).card ≤
      (((Ico a (a + M)).filter fun k : ℕ => ε < ‖f k‖).filter
        fun k => j < k + N ∧ k ≤ j + N).card := by
  apply card_le_card_of_injOn Int.toNat
  · intro i hi
    obtain ⟨hi, hlarge⟩ := mem_filter.mp hi
    rw [SampleGap.window, hj, mem_Ico] at hi
    have hi0 : 0 ≤ i := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
      by omega, by omega⟩
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hi0]
  · intro i hi k hk heq
    have hi' := (mem_filter.mp hi).1
    have hk' := (mem_filter.mp hk).1
    rw [SampleGap.window, hj, mem_Ico] at hi' hk'
    omega

private noncomputable def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

private lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private lemma chord (x : ℝ) : ‖cis x - 1‖ = 2 * |Real.sin (x / 2)| := by
  rw [cis, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma chord_le (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have he : cis x - cis y = (cis (x - y) - 1) * cis y := by
    unfold cis
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [he, norm_mul, norm_cis, mul_one, chord]
  have hs := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hs
  linarith

private lemma cis_arg {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := by
  simpa [cis, hz, mul_comm] using Complex.norm_mul_exp_arg_mul_I z

private lemma small_arg {z : ℂ} (hβ : 0 < β) (hz : ‖z‖ = 1) (hcap : ‖1 - z‖ ≤ β / 2) :
    |z.arg| < 4 * β / 5 := by
  have ha := Complex.abs_arg_le_pi z
  have he := chord z.arg
  rw [cis_arg hz, norm_sub_rev] at he
  have hu : |z.arg / 2| = |z.arg| / 2 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs : 2 / Real.pi * (|z.arg| / 2) ≤ β / 4 := by
    calc
      _ ≤ Real.sin (|z.arg| / 2) := Real.mul_le_sin (by positivity) (by linarith)
      _ = |Real.sin (z.arg / 2)| := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hu]; linarith [Real.pi_pos]), hu]
      _ ≤ β / 4 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hs
  linarith [mul_lt_mul_of_pos_right Real.pi_lt_d2 hβ]

private noncomputable def phase (a M : ℕ) (β x : ℝ) : ℝ := 2 * β / M * (x - a - M / 2)

/-- The unit cap of chord radius β/2 lies entirely inside the trimmed block. -/
private lemma cap_parameter {z : ℂ} (hM : 0 < M) (htrim : 10 * N ≤ M)
    (hβ : 0 < β) (hz : ‖z‖ = 1) (hcap : ‖1 - z‖ ≤ β / 2) (a : ℕ) :
    ∃ x : ℝ, (a : ℝ) + N ≤ x ∧ x + N < (a : ℝ) + M ∧ cis (phase a M β x) = z := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hnm : (10 : ℝ) * N ≤ M := by exact_mod_cast htrim
  obtain ⟨hl, hr⟩ := abs_lt.mp (small_arg hβ hz hcap)
  have hl' : -(4 / 5 : ℝ) < z.arg / β := (lt_div_iff₀ hβ).mpr (by linarith)
  have hr' : z.arg / β < 4 / 5 := (div_lt_iff₀ hβ).mpr (by linarith)
  refine ⟨a + (M : ℝ) / 2 + z.arg / β * M / 2, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_right hl' hm]
  · linarith [mul_lt_mul_of_pos_right hr' hm]
  · have he : phase a M β (a + (M : ℝ) / 2 + z.arg / β * M / 2) = z.arg := by
      unfold phase
      field_simp
      ring
    rw [he, cis_arg hz]

private lemma cell_distance (hM : 0 < M) (hβ : 0 < β)
    (hl : (j : ℝ) ≤ x) (hr : x < (j : ℝ) + 1) (a : ℕ) :
    ‖cis (phase a M β x) - cis (phase a M β (j + 1 / 2 : ℝ))‖ ≤ β / M := by
  apply (chord_le _ _).trans
  have hx : |x - j - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show phase a M β x - phase a M β (j + 1 / 2 : ℝ) =
        2 * β / M * (x - j - 1 / 2) by unfold phase; ring,
      abs_mul, abs_of_pos (show 0 < 2 * β / M by positivity)]
  calc
    _ ≤ 2 * β / M * (1 / 2) := by gcongr
    _ = _ := by ring

private lemma good_window {ε : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hl : (a : ℝ) + N ≤ x) (hr : x + N < (a : ℝ) + M)
    (hfar : ∀ j ∈ exceptional (Ico a (a + M))
        ((Ico a (a + M)).filter fun k : ℕ => ε < ‖f k‖) N b,
      β / M < ‖cis (phase a M β x) - cis (phase a M β (j + 1 / 2 : ℝ))‖) :
    ((SampleGap.window x N).filter fun i : ℤ => ε < ‖f i‖).card ≤ b := by
  let j := ⌊x⌋₊
  have hx : 0 ≤ x := le_trans (by positivity) hl
  have hj : ⌊x⌋ = (j : ℤ) := (Int.natCast_floor_eq_floor hx).symm
  have h1 : a + N ≤ j := Nat.le_floor (by simpa using hl)
  have h2 : j + N < a + M := by
    have hj' : (j : ℝ) + N < (a : ℝ) + M :=
      (add_le_add_left (Nat.floor_le hx) _).trans_lt hr
    exact_mod_cast hj'
  refine (window_count hj h1 h2).trans ?_
  by_contra! hbad
  have hjm : j ∈ Ico a (a + M) := mem_Ico.mpr ⟨by omega, by omega⟩
  exact (hfar j (mem_filter.mpr ⟨hjm, hbad⟩)).not_ge
    (cell_distance hM hβ (Nat.floor_le hx) (Nat.lt_floor_add_one x) a)

/-- Every sufficiently wide block has a positive proportion of large samples.
The last hypothesis is the deterministic scalar estimate supplied by
`SampleGap.scale_bound`. The block and all its sample indices are natural. -/
theorem many_samples {a M N b : ℕ} {β n : ℝ} {R : ℂ → ℂ} {f : ℝ → ℂ}
    (hM : 0 < M) (htrim : 10 * N ≤ M) (hb : b < N) (hb' : b = N / 1000)
    (hn : 2 ≤ n) (hβ : 0 < β) (hβ' : β ≤ 1 / 10) (hscale : 300 ≤ β * Real.log n)
    (hR : DifferentiableOn ℂ R {z | ‖z‖ ≤ 1})
    (ha : 2 / 3 ≤ ‖R (1 / 4)‖)
    (hgeom : ∀ z : ℂ, ‖z‖ ≤ 1 → (1 - ‖z‖) * ‖R z‖ ≤ 1)
    (hmax : ∀ z : ℂ, ‖z‖ = 1 → ‖R z‖ ≤ n)
    (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, ‖iteratedDeriv (2 * (N - b)) f x‖ ≤ n * (Real.pi / 2) ^ (2 * (N - b)))
    (hparam : ∀ x : ℝ, ‖f x‖ =
      ‖R (Complex.exp (Complex.I * ↑(2 * β / M * (x - a - M / 2) : ℝ)))‖)
    (hbound : let r := N - b
      (2 * (r : ℝ) + 1) * (N.choose b : ℝ)^2 *
        (n * (Real.pi / 2 / 2)^(2*r) + r * (1/n^2)) ≤ 1/n) :
    M ≤ 1000000 * ((Ico a (a + M)).filter (fun k : ℕ => 1/n^2 < ‖f k‖)).card := by
  let T := (Ico a (a + M)).filter (fun k : ℕ => 1/n^2 < ‖f k‖)
  let B := exceptional (Ico a (a + M)) T N b
  let c := fun j : ℕ => cis (phase a M β (j + 1 / 2 : ℝ))
  have hn0 : 0 < n := by linarith
  by_contra! hs
  change 1000000 * T.card < M at hs
  have hcount : (500 : ℝ) * B.card ≤ M := by
    have hB : B.card ≤ 2000 * T.card := exceptional_card _ _ hb'
    exact_mod_cast (show 500 * B.card ≤ M by omega)
  have hsize : (B.card : ℝ) * (β / M) ≤ β / 500 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hcount hβ.le]
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → ‖R z‖ ≤ Real.exp (Real.log n) := by
    rwa [Real.exp_log hn0]
  obtain ⟨z, hz, hcap, hlarge, hfar⟩ := ArcPeak.exists_large_on_arc
    (e := c) hβ hβ' hL hscale (by positivity) hsize
    (fun _ _ => norm_cis _) hR ha hgeom hcircle
  obtain ⟨x, hl, hr, he⟩ := cap_parameter hM htrim hβ hz hcap a
  rw [← he] at hfar hlarge
  have hw := good_window (b := b) (f := f) (ε := 1/n^2) hM hβ hl hr hfar
  have hsmall : ‖f x‖ ≤ 1 / n :=
    (SampleGap.pointwise_binomial hb (by positivity) hn0.le hf hd hw).trans hbound
  rw [hparam] at hsmall
  rw [Real.exp_neg, Real.exp_log hn0, ← one_div] at hlarge
  exact hlarge.not_ge hsmall

end ArcCells

/-! Numerical scale for interpolation with missing integer samples. -/
namespace SampleGap

open Finset Filter Real

/-- Use a single term of (1+1/1000)^N, including when b vanishes. -/
theorem sparse_choose {N b : ℕ} (hb : 1000*b ≤ N) :
    (N.choose b : ℝ) ≤ exp (11 * N / 1000) := by
  have hterm : (1/1000:ℝ)^b * N.choose b ≤ ((1/1000:ℝ)+1)^N := by
    rw [add_pow]
    simpa only [one_pow, mul_one] using
      (single_le_sum (f := fun i => (1/1000:ℝ)^i * 1^(N-i) * N.choose i)
        (fun _ _ => by positivity) (mem_range.mpr (show b < N+1 by omega)))
  have hbase : (1000:ℝ) ≤ exp 10 := by
    calc
      _ ≤ (2:ℝ)^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hscale : (1000:ℝ)*b ≤ N := by exact_mod_cast hb
  calc
    (N.choose b : ℝ) = (1000:ℝ)^b * ((1/1000:ℝ)^b * N.choose b) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ (exp 10)^b * (exp (1/1000))^N :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hbase b)
        (hterm.trans (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) N))
        (by positivity) (by positivity)
    _ ≤ exp (11 * N / 1000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith

private theorem linear_factor {N r : ℕ} (hN : (8000000:ℝ) ≤ N) (hr : r ≤ N) :
    2 * (r:ℝ) + 1 ≤ exp (N / 1000) := by
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast hr
  calc
    _ ≤ ((N:ℝ)/2000 + 1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg N)]
    _ ≤ (exp (N / 2000))^2 :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

private theorem decay_estimate {n : ℝ} {N b : ℕ} (hn : 0 < n)
    (hlo : 5 * log n ≤ N) (hhi : (N:ℝ) ≤ 40 * log n) (hb : 1000*b ≤ N) :
    let r := N-b
    n * (n * (π/2/2)^(2*r) + r * (1/n^2)) ≤ exp (-(N:ℝ)/40) * (r+1) := by
  intro r
  have hbase : π/2/2 ≤ exp (-3/14) := by
    linarith [Real.pi_lt_d4, Real.add_one_le_exp (-3/14)]
  have hr : (999:ℝ)*N ≤ 1000*r := by
    exact_mod_cast (show 999*N ≤ 1000*r by unfold r; omega)
  have hmain : n^2 * (π/2/2)^(2*r) ≤ exp (-(N:ℝ) / 40) := by
    calc
      _ ≤ n^2 * (exp (-3/14))^(2*r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (sq_nonneg _)
      _ = exp (2 * log n + (↑(2*r) : ℝ) * (-3/14)) := by
        rw [Real.exp_add, Real.exp_nat_mul, two_mul (log n), Real.exp_add, Real.exp_log hn, sq]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        linarith
  have hnoise : 1/n ≤ exp (-(N:ℝ)/40) := by
    calc
      _ = exp (-log n) := by rw [Real.exp_neg, exp_log hn, one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ = n^2 * (π/2/2)^(2*r) + r * (1/n) := by field_simp
    _ ≤ exp (-(N:ℝ)/40) + r * exp (-(N:ℝ)/40) := by
      exact add_le_add hmain (mul_le_mul_of_nonneg_left hnoise (by positivity))
    _ = _ := by ring

/-- This covers the full range from five to forty logarithms and permits
any omission budget at most one thousandth of the window radius. -/
theorem scale_bound {n : ℝ} {N b : ℕ} (hn : 0 < n) (hN : (8000000:ℝ) ≤ N)
    (hlo : 5 * log n ≤ N) (hhi : (N:ℝ) ≤ 40 * log n) (hb : 1000*b ≤ N) :
    let r := N-b
    (2*(r:ℝ)+1) * (N.choose b : ℝ)^2 *
      (n * (π/2/2)^(2*r) + r*(1/n^2)) ≤ 1/n := by
  intro r
  have hfac := linear_factor hN (show r ≤ N from Nat.sub_le _ _)
  have hr : (r:ℝ)+1 ≤ exp (N / 1000) := by
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) r]) hfac
  have hbin := pow_le_pow_left₀ (by positivity) (sparse_choose hb) 2
  have hmain := mul_le_mul hfac hbin (by positivity) (by positivity)
  have he := (decay_estimate hn hlo hhi hb).trans
    (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  rw [le_div_iff₀ hn, mul_assoc, mul_comm _ n]
  refine (mul_le_mul hmain he (by positivity) (by positivity)).trans ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_one_iff]
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Numerical specialization of the interpolation bound at the WC04 scale. -/
theorem eventual_scale :
    ∀ᶠ n : ℝ in atTop,
      let N := ⌈5 * Real.log n⌉₊
      let b := N / 1000
      let r := N-b
      b < N ∧ (2*(r:ℝ)+1) * (N.choose b : ℝ)^2 *
        (n * (π/2/2)^(2*r) + r*(1/n^2)) ≤ 1/n := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1600000),
    eventually_gt_atTop (0:ℝ)] with n hl hn
  intro N b r
  have hlo : 5 * log n ≤ N := Nat.le_ceil _
  have hhi : (N:ℝ) ≤ 40 * log n :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 5 * log n)).le.trans (by linarith)
  have hN : (8000000:ℝ) ≤ N := by linarith
  have hN' : 8000000 ≤ N := by exact_mod_cast hN
  have hb : 1000*b ≤ N := by unfold b; omega
  exact ⟨by omega, scale_bound hn hN hlo hhi hb⟩

end SampleGap

/-! Uniform bounds for a sparse polynomial and its centered exponential sum. -/

noncomputable section

namespace SparseArc

open Finset Real
open scoped ContDiff

def Q (T : Finset ℕ) (v : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ T, v j * z ^ j

def R (T : Finset ℕ) (v : ℕ → ℂ) (p : ℕ) (x₀ : ℝ) (z : ℂ) : ℂ :=
  Q T v (Complex.exp (Complex.I * ↑((2 * π / p) * x₀)) * z)

/-- Centering the frequencies for indices in [0, d] halves the uniform bound. -/
def freq (p d j : ℕ) : ℝ := π / (p : ℝ) * (2 * (j : ℝ) - (d : ℝ))

def f (T : Finset ℕ) (v : ℕ → ℂ) (p d : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ T, v j * Complex.exp (Complex.I * ↑(freq p d j) * ↑x)

variable {T : Finset ℕ} {v : ℕ → ℂ} {p d n : ℕ}

theorem differentiable_R (T : Finset ℕ) (v : ℕ → ℂ) (p : ℕ) (x₀ : ℝ) :
    Differentiable ℂ (R T v p x₀) := by
  unfold R Q
  apply Differentiable.fun_sum
  intro j _
  fun_prop

theorem differentiableOn_R (T : Finset ℕ) (v : ℕ → ℂ) (p : ℕ) (x₀ : ℝ) :
    DifferentiableOn ℂ (R T v p x₀) (Metric.closedBall 0 1) :=
  (differentiable_R T v p x₀).differentiableOn

theorem norm_Q_le (hv : ∀ j ∈ T, ‖v j‖ = 1) (z : ℂ) :
    ‖Q T v z‖ ≤ ∑ j ∈ T, ‖z‖ ^ j := by
  refine (norm_sum_le T _).trans_eq ?_
  exact sum_congr rfl fun j hj => by rw [norm_mul, hv j hj, one_mul, norm_pow]

private theorem geom_bound (T : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - r) * ∑ j ∈ T, r ^ j ≤ 1 := by
  have hsub : T ⊆ range (T.sup id + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc
    _ ≤ (1 - r) * ∑ j ∈ range (T.sup id + 1), r ^ j :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr _)
        (sub_nonneg.mpr hr')
    _ = 1 - r ^ (T.sup id + 1) := by rw [mul_comm, geom_sum_mul_neg]
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr _)

theorem norm_R_disk (hv : ∀ j ∈ T, ‖v j‖ = 1) (p : ℕ) (x₀ : ℝ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : (1 - ‖z‖) * ‖R T v p x₀ z‖ ≤ 1 := by
  have h := norm_Q_le hv (Complex.exp (Complex.I * ↑((2 * π / p) * x₀)) * z)
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz)).trans
    (geom_bound T (norm_nonneg z) hz)

theorem norm_R_circle (hv : ∀ j ∈ T, ‖v j‖ = 1) (hn : T.card ≤ n) (p : ℕ) (x₀ : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖R T v p x₀ z‖ ≤ (n : ℝ) := by
  refine (norm_Q_le hv _).trans ?_
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, hz, one_pow, sum_const,
    nsmul_eq_mul, mul_one]
  exact_mod_cast hn

theorem norm_Q_quarter (h0 : 0 ∈ T) (hv : ∀ j ∈ T, ‖v j‖ = 1)
    (z : ℂ) (hz : ‖z‖ = 1 / 4) : 2 / 3 ≤ ‖Q T v z‖ := by
  have hg := geom_bound T (norm_nonneg z) (by rw [hz]; norm_num)
  rw [← T.add_sum_erase (fun j => ‖z‖ ^ j) h0, pow_zero] at hg
  have ht := norm_Q_le (T := T.erase 0) (v := v)
    (fun j hj => hv j (mem_of_mem_erase hj)) z
  have hdecomp : Q T v z = v 0 + Q (T.erase 0) v z := by
    unfold Q
    rw [← T.add_sum_erase (fun j => v j * z ^ j) h0, pow_zero, mul_one]
  have hl := norm_sub_norm_le (v 0) (-Q (T.erase 0) v z)
  rw [norm_neg, sub_neg_eq_add, ← hdecomp, hv 0 h0] at hl
  rw [hz] at hg ht
  linarith

theorem norm_R_quarter (h0 : 0 ∈ T) (hv : ∀ j ∈ T, ‖v j‖ = 1) (p : ℕ) (x₀ : ℝ) :
    2 / 3 ≤ ‖R T v p x₀ (1 / 4)‖ := by
  refine norm_Q_quarter h0 hv _ ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_div, norm_one,
    Complex.norm_ofNat]

theorem contDiff_f (T : Finset ℕ) (v : ℕ → ℂ) (p d : ℕ) :
    ContDiff ℝ ∞ (f T v p d) := by
  unfold f
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul contDiff_const
  apply ContDiff.cexp
  exact contDiff_const.mul Complex.ofRealCLM.contDiff

theorem iteratedDeriv_f (T : Finset ℕ) (v : ℕ → ℂ) (p d t : ℕ) :
    iteratedDeriv t (f T v p d) = fun x : ℝ =>
      ∑ j ∈ T, v j * (Complex.I * ↑(freq p d j)) ^ t *
        Complex.exp (Complex.I * ↑(freq p d j) * ↑x) := by
  induction t with
  | zero => funext x; simp [f]
  | succ t ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro j _
    let c := Complex.I * ↑(freq p d j)
    have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    have h' := ((h.const_mul c).cexp).const_mul (v j * c ^ t)
    rw [mul_one, ← mul_assoc, mul_right_comm, mul_assoc (v j), ← pow_succ] at h'
    exact h'

theorem abs_freq_le {j : ℕ} (hp : 0 < p) (hd : 2 * d ≤ p) (hj : j ≤ d) :
    |freq p d j| ≤ π / 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd' : 2 * (d : ℝ) ≤ p := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hm : |2 * (j : ℝ) - d| ≤ d := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [freq, abs_mul, abs_of_nonneg (show 0 ≤ π / (p : ℝ) by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hp' (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left hd' Real.pi_pos.le]

theorem norm_iteratedDeriv_f (hv : ∀ j ∈ T, ‖v j‖ = 1) (hn : T.card ≤ n)
    (hp : 0 < p) (hd : 2 * d ≤ p) (hT : ∀ j ∈ T, j ≤ d) (t : ℕ) (x : ℝ) :
    ‖iteratedDeriv t (f T v p d) x‖ ≤ (n : ℝ) * (π / 2) ^ t := by
  rw [iteratedDeriv_f]
  refine (norm_sum_le T _).trans ?_
  calc
    _ ≤ ∑ _j ∈ T, (π / 2) ^ t := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, hv j hj, one_mul, norm_pow, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_freq_le hp hd (hT j hj)) t
    _ = (T.card : ℝ) * (π / 2) ^ t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (π / 2) ^ t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

theorem f_eq_phase_mul_Q (T : Finset ℕ) (v : ℕ → ℂ) (p d : ℕ) (x : ℝ) :
    f T v p d x =
      Complex.exp (Complex.I * ↑(-(π / p) * (d : ℝ) * x)) *
      Q T v (Complex.exp (Complex.I * ↑((2 * π / p) * x))) := by
  unfold f Q
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  unfold freq
  push_cast
  ring

theorem norm_f_eq_Q (T : Finset ℕ) (v : ℕ → ℂ) (p d : ℕ) (x : ℝ) :
    ‖f T v p d x‖ = ‖Q T v (Complex.exp (Complex.I * ↑((2 * π / p) * x)))‖ := by
  rw [f_eq_phase_mul_Q, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

theorem R_on_arc (T : Finset ℕ) (v : ℕ → ℂ) (p : ℕ) (x₀ x : ℝ) :
    R T v p x₀ (Complex.exp (Complex.I * ↑((2 * π / p) * (x - x₀)))) =
      Q T v (Complex.exp (Complex.I * ↑((2 * π / p) * x))) := by
  rw [R, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← mul_add,
    show x₀ + (x - x₀) = x by ring]

theorem norm_f_eq_R (T : Finset ℕ) (v : ℕ → ℂ) (p d : ℕ) (x₀ x : ℝ) :
    ‖f T v p d x‖ =
      ‖R T v p x₀ (Complex.exp (Complex.I * ↑((2 * π / p) * (x - x₀))))‖ := by
  rw [R_on_arc, norm_f_eq_Q]

end SparseArc

end
