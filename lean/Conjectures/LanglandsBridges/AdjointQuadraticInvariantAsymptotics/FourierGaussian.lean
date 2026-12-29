import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierTwist

noncomputable section
open scoped Classical
open Filter Topology ACG EIC
namespace AQ.Walk

def simple (a : I) : Node :=
  ⟨.inl ⟨e a, rt_e a⟩, mem_core.mpr (by
    change (ht (e a)).natAbs ≤ 23
    simp [ht, e])⟩

theorem psi_e (t : Ang) (a : I) :
    psi t (e a) = Complex.exp ((t a : ℂ) * Complex.I) := by
  simp [psi, e, ite_mul]

theorem paths (a : I) :
    ∃ r k : Node, r ≠ k ∧ wtL r.val = 0 ∧ wtL k.val = e a ∧
      graph r r = 1 ∧ graph r k = 1 ∧ graph k r = 1 := by
  obtain ⟨b, hb⟩ := exists_ne a
  refine ⟨toral b, simple a, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro he
    have he' := congrArg Subtype.val he
    cases he'
  · simp [graph, matN, toral, Std]
  · simp [graph, matN, toral, simple, Std, e, hb.symm]
  · simp [graph, matN, toral, simple, Std, e, hb.symm]

theorem flow_back (r j : Node) (hr : graph r j = 1) (hj : graph j r = 1) :
    flow r j * flow j r = 1 / R ^ 2 := by
  simp only [flow, normMat, Matrix.of_apply, hr, hj]
  field_simp [rad_pos.ne', (u_pos r).ne', (u_pos j).ne']

theorem pair_loss (t : Ang) (a : I) (ha : |t a| ≤ Real.pi)
    (r k : Node) (hr : wtL r.val = 0) (hk : wtL k.val = e a)
    (hrr : graph r r = 1) (hrk : graph r k = 1) (hkr : graph k r = 1) :
    ‖tilted t r r * tilted t r r + tilted t r k * tilted t k r‖ +
      ((1 / R ^ 2) / Real.pi ^ 2) * |t a| ^ 2 ≤
      flow r r * flow r r + flow r k * flow k r := by
  let c : ℝ := 1 / R ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have he : tilted t r r * tilted t r r + tilted t r k * tilted t k r =
      (c : ℂ) * (1 + Complex.exp ((t a : ℂ) * Complex.I)) := by
    simp only [tilted, Matrix.of_apply, hr, hk, psi_zero, psi_e, mul_one]
    rw [mul_right_comm _ (Complex.exp _), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      flow_back r r hrr hrr, flow_back r k hrk hkr, mul_add, mul_one]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
    flow_back r r hrr hrr, flow_back r k hrk hkr]
  have hl := mul_le_mul_of_nonneg_left (unit_gap (t a) ha) hc
  change c * _ + c / _ * _ ≤ c + c
  rw [mul_add, div_pow, ← mul_div_assoc, mul_two] at hl
  rw [show c / Real.pi ^ 2 * |t a| ^ 2 = c * |t a| ^ 2 / Real.pi ^ 2 by ring]
  exact hl

theorem max_coord (t : Ang) : ∃ a : I, ‖t‖ = |t a| := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun i => ‖t i‖) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  rw [← Real.norm_eq_abs]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ha i (Finset.mem_univ _))
    (norm_le_pi_norm t _)

theorem local_loss (t : Ang) (ht : t ∈ box) :
    ∃ r, ‖(tilted t ^ 2) r r‖ + (1 / R ^ 2 / Real.pi ^ 2) * ‖t‖ ^ 2 ≤ (flow ^ 2) r r := by
  obtain ⟨a, ha⟩ := max_coord t
  obtain ⟨r, k, hrk, hr, hk, hrr, hrk', hkr⟩ := paths a
  refine ⟨r, ?_⟩
  rw [ha, pow_two, pow_two flow, Matrix.mul_apply, Matrix.mul_apply]
  refine lose_pair _ _ (fun i => ?_) r k hrk
    (pair_loss t a (abs_le.mpr ⟨ht.1 a, ht.2 a⟩) r k hr hk hrr hrk' hkr)
  rw [norm_mul]
  exact mul_le_mul (tilted_dom t _ _) (tilted_dom t _ _) (norm_nonneg _) (stochastic.nn _ _)

theorem gaussian :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Ang, scale n • x ∈ box →
      ‖(Matrix.trace (tilted (scale n • x) ^ n)).re‖ ≤
        (Fintype.card Node : ℝ) * Real.exp (-κ * ‖x‖ ^ 2) := by
  let _ : Nonempty Node := ⟨toral 0⟩
  have hr := rad_pos
  obtain ⟨κ,hκ,h⟩ := stochastic.trace_gauss
    (show 0 < 1 / R ^ 2 / Real.pi ^ 2 by positivity)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hn hp x hx
  have hp' : (n : ℝ) * ‖scale n • x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, scale_sq hp, one_mul]
  have hbound := hn _ _ (tilted_dom _) (local_loss _ hx)
  rw [hp'] at hbound
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hbound

end AQ.Walk
