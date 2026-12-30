import Mathlib

theorem Conjectures.Liuxiv.MaassSelbergShiftedFlux : (∀ (T : ℕ) (q : ℝ), 1 < q →
  let U := fun x : ℂ => x ^ T / (1 - x⁻¹)
  let R := fun (a b x : ℂ) => a * U x + b * U (x⁻¹)
  let S := fun (a b x : ℂ) =>
    ∑ j ∈ Finset.range (T + 1), (a * x ^ j + b * (x⁻¹) ^ j)
  let X := fun s t : ℂ => Complex.exp ((Real.log q : ℂ) * (s + star t))
  (∀ a b x : ℂ, x ≠ 0 → x ≠ 1 →
    R a b x = (a * x ^ T - b * (x⁻¹) ^ (T + 1)) / (1 - x⁻¹) ∧
    S a b x = R a b x - (a * x⁻¹ - b) / (1 - x⁻¹)) ∧
  (∀ a b : ℂ, S a b 1 = ((T : ℂ) + 1) * (a + b)) ∧
  (∀ a b s t : ℂ, star (R a b (X s t)) = R (star a) (star b) (X t s) ∧
    star (S a b (X s t)) = S (star a) (star b) (X t s)) ∧
  ∀ (m d : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)
    (A : ℂ → Matrix (Fin d) (Fin d) ℂ),
    H.conjTranspose = H → ContinuousOn A {z : ℂ | ‖z‖ = 1} →
    (∀ z : ℂ, ‖z‖ = 1 → z ≠ star z → ∃ Y : Matrix (Fin m) (Fin d) ℂ,
      C.conjTranspose * Y = 1 + A z ∧
      H * Y + C * (z⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) + z • A z) =
        (z + z⁻¹) • Y) →
    ∀ z : ℂ, ‖z‖ = 1 → (A z).conjTranspose * A z = 1) := by
  intro T q _ U R S X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x h h1
    have h2 : x⁻¹ ≠ 1 := inv_ne_one.mpr h1
    have h3 := sub_ne_zero.mpr h1
    have h4 := sub_ne_zero.mpr h2
    have h5 := sub_ne_zero.mpr h1.symm
    have h6 := sub_ne_zero.mpr h2.symm
    unfold S R U
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, geom_sum_eq h1, geom_sum_eq h2, inv_inv]
    simp only [pow_succ]
    constructor <;> field_simp <;> ring
  · intro a b
    simp [S,mul_add]
  · intro a b s t
    have hx : star (X s t) = X t s := by
      simp [X, ← Complex.exp_conj, add_comm]
    simp only [S, R, U, star_add, star_mul, star_sum, star_pow, star_div₀, star_sub,
      star_one, star_inv₀, hx, mul_comm, and_self]
  · intro m d H C A hh ha hy
    have good (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ star z) : (A z).conjTranspose * A z = 1 := by
      obtain ⟨Y, h1, h2⟩ := hy z hz hne
      have hs : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
      have hs' : star (z⁻¹) = z := by rw [← hs, star_star]
      have hc := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hc
      have he := congrArg (fun M => Y.conjTranspose * M) h2
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_smul] at he
      have he' := congrArg Matrix.conjTranspose he
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hh, hs', hs, star_add] at he'
      rw [← Matrix.mul_assoc, add_comm z⁻¹ z] at he'
      have h := add_left_cancel (he.trans he'.symm)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one] at h
      have hv : (z - z⁻¹) • ((A z).conjTranspose * A z - (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
        linear_combination (norm := module) h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr (hs ▸ hne)))
    intro z hz
    by_cases he : z = star z
    · let p (t : ℝ) := z * Complex.exp (t * Complex.I)
      have hp : Continuous p := by unfold p; fun_prop
      have hu (t : ℝ) : ‖p t‖ = 1 := by simp [p, hz]
      have hA : Continuous (fun t => A (p t)) := ha.comp_continuous hp hu
      have hB : Continuous (fun t => (A (p t)).conjTranspose * A (p t)) :=
        hA.matrix_conjTranspose.mul hA
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (A (p t)).conjTranspose * A (p t) = 1 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)] with t ht ht'
        apply good _ (hu t)
        intro h
        unfold p at h
        rw [star_mul, ← he, mul_comm _ z] at h
        have nz : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
        have hs := congrArg Complex.im (mul_left_cancel₀ nz h)
        simp [Complex.exp_mul_I] at hs
        rw [← Complex.ofReal_sin, Complex.ofReal_re] at hs
        linarith [Real.sin_pos_of_pos_of_lt_pi ht ht']
      have heq := tendsto_nhds_unique (hB.continuousAt.continuousWithinAt (x := 0) (s := Set.Ioi 0)) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      simpa [p] using heq
    exact good z hz he


