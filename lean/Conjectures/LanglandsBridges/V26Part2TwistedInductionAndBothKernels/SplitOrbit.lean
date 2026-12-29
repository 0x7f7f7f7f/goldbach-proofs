import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDepth

/-! Finite orbits of smooth functions under bounded matrix groups. -/

namespace LiuSplit

noncomputable section

open LiuInert.Inert (Scale)

variable {H k : Type} [Group H] [NontriviallyNormedField k] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n}

def orbit (J : Subgroup H) (u : H → ℂ) := Set.range fun a : J => rt a.val u

lemma norm_level (s : Scale k q ord π) (g : H →* Mat k n) (x : Fin n → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ level s g x, ∀ i j, ‖g a i j‖ ≤ R := by
  obtain ⟨m, hm⟩ := exists_nat_gt (‖wt x‖ + ‖wt x‖)
  refine ⟨(q : ℝ)^m, pow_pos s.ds.pos _, ?_⟩
  intro a ha i j
  by_cases h : g a i j = 0
  · rw [h, norm_zero]
    exact (pow_pos s.ds.pos _).le
  have hi := (le_abs_self _).trans (show |wt x i| ≤ ‖wt x‖ from norm_le_pi_norm _ i)
  have hj := (neg_le_abs _).trans (show |wt x j| ≤ ‖wt x‖ from norm_le_pi_norm _ j)
  have he : -(ord (g a i j) : ℝ) ≤ m := by linarith only [ha.1 i j h, hm, hi, hj]
  rw [s.hn _ h, ← zpow_natCast, zpow_le_zpow_iff_right₀ s.ds.big]
  exact_mod_cast he

/-- Compactness of the ambient closed ball suffices, so there is no need
to prove that the chosen subgroup is closed in the matrix topology. -/
lemma finite_orbit [LocallyCompactSpace k] (s : Scale k q ord π) {u : H → ℂ}
    (hu : smooth g u) (J : Subgroup H) (R : ℝ) (hR : 0 < R)
    (hb : ∀ a ∈ J, ∀ i j, ‖g a i j‖ ≤ R) : (orbit J u).Finite := by
  classical
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  obtain ⟨ε, hε, hu⟩ := hu
  let A := fun (a : J) (p : Idx n × Idx n) => g a.val p.1 p.2
  have ht : TotallyBounded (Set.range A) := by
    apply (isCompact_closedBall (0 : Idx n × Idx n → k) R).totallyBounded.subset
    rintro _ ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    exact fun p => hb a.val a.property p.1 p.2
  obtain ⟨T, hs, hf, hc⟩ := Metric.finite_approx_of_totallyBounded ht
    (ε / R) (div_pos hε hR)
  choose b hrep using fun y : T => hs y.property
  let _ := hf.fintype
  refine (Set.finite_range (fun y : T => rt (b y).val u)).subset ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self a))
  let c := b ⟨y, hy⟩
  have hclose : ‖A a - A c‖ < ε / R := by
    rw [show A c = y from hrep ⟨y, hy⟩, ← dist_eq_norm]
    exact Metric.mem_ball.mp hdist
  have hsmall : ∀ i j, ‖(g (c.val⁻¹ * a.val) - 1) i j‖ < ε := by
    intro i j
    have he : g (c.val⁻¹ * a.val) - 1 = g c.val⁻¹ * (g a.val - g c.val) := by
      rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
    rw [he, Matrix.mul_apply]
    refine lt_of_le_of_lt (LiuInert.Inert.nsum s.ds.na _ _
      (mul_nonneg hR.le (norm_nonneg (A a - A c))) ?_) ?_
    · intro l _
      rw [norm_mul]
      exact mul_le_mul (hb _ (J.inv_mem c.property) i l) (norm_le_pi_norm (A a - A c) (l,j))
        (norm_nonneg _) hR.le
    · rw [mul_comm]
      exact (lt_div_iff₀ hR).mp hclose
  refine ⟨⟨y, hy⟩, funext fun z => ?_⟩
  change u (z * c.val) = u (z * a.val)
  simpa only [← mul_assoc, mul_inv_cancel_right] using (hu _ hsmall (z * c.val)).symm

lemma finite_level_orbit [LocallyCompactSpace k] (s : Scale k q ord π)
    {u : H → ℂ} (hu : smooth g u) (x : Fin n → ℝ) : (orbit (level s g x) u).Finite := by
  obtain ⟨R, hR, hb⟩ := norm_level s g x
  exact finite_orbit s hu _ _ hR hb

end

end LiuSplit
