import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Adapted

noncomputable section
open scoped Classical Matrix
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

private theorem mat_cc_zero (M : Matrix U U (O K)) (x : U → O K)
    (hx : ∀ i, constantCoeff (x i) = 0) (i : U) :
    constantCoeff (M.mulVec x i) = 0 := by
  simp [Matrix.mulVec, dotProduct, hx]

private theorem mat_directional (M : Matrix U U (O K)) (x : U → O K)
    (hx : ∀ i, constantCoeff (x i) = 0) (v : P → K) (i : U) :
    directional v (M.mulVec x i) =
      (M.map constantCoeff).mulVec (fun j => directional v (x j)) i := by
  simp [Matrix.mulVec, dotProduct, directional_mul, hx]

private theorem mat_directional_inj {M : Matrix U U (O K)} (hM : IsUnit M.det)
    (x : U → O K) (hx : ∀ i, constantCoeff (x i) = 0)
    (r : U → O K) (hr : ∀ i, IsUnit (r i)) (v w : P → K)
    (h : ∀ i, directional v (r i * M.mulVec x i) = directional w (r i * M.mulVec x i)) :
    ∀ i, directional v (x i) = directional w (x i) := by
  have hu : IsUnit (M.map (constantCoeff : O K →+* K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hM.map _
  have he : (fun i => directional v (x i)) = fun i => directional w (x i) := by
    apply Matrix.mulVec_injective_of_isUnit hu
    funext i
    have hi := h i
    rw [directional_mul, directional_mul, mat_cc_zero M x hx,
      mul_zero, mul_zero, add_zero, add_zero, mat_directional M x hx, mat_directional M x hx] at hi
    exact mul_left_cancel₀ (isUnit_iff_constantCoeff.mp (hr i)).ne_zero hi
  exact congrFun he

private theorem leg_directional_inj {s : O K} (hs : coeff (Finsupp.single 33 1) s ≠ 0)
    (v w : P → K) (hu : ∀ i, v (uid i) = w (uid i)) (hc : v 32 = w 32)
    (hd : directional v s = directional w s) : v = w := by
  have he (i : P) (hi : i ≠ 33) : v i = w i := by
    rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
    · exact hu j
    · exact hc
    · exact (hi rfl).elim
  funext i
  by_cases h : i = 33
  · subst i
    have hz : (∑ j, coeff (Finsupp.single j 1) s * (v j - w j)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hd
    rw [Finset.sum_eq_single_of_mem 33 (Finset.mem_univ _)
      (fun j _ hj => by rw [he j hj, sub_self, mul_zero])] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  · exact he i h

/-- First recover the direction of chi. The invertible matrix recovers the
directions of the paired variables, leaving only the last coordinate. -/
private theorem normalize_change {M : Matrix U U (O K)} (hM : IsUnit M.det)
    (b r : U → O K) (hr : ∀ i, IsUnit (r i)) (t s : O K)
    (hs₀ : constantCoeff s = 0) (hs₁ : coeff (Finsupp.single 33 1) s ≠ 0) :
    ∃ ψ : O K ≃ₐ[K] O K,
      (∀ i, ψ (uvar i) = r i * M.mulVec (fun j => uvar j + b j * (chi * t)) i) ∧
      ψ chi = chi ∧ ψ leg = s := by
  let x : U → O K := fun j => uvar j + b j * (chi * t)
  let F : P → O K := pack (fun i => r i * M.mulVec x i) chi s
  have hx (i : U) : constantCoeff (x i) = 0 := by simp [x, uvar, chi]
  have hz (i : P) : constantCoeff (F i) = 0 := by
    unfold F
    rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
    · rw [pack_uid, map_mul, mat_cc_zero M x hx, mul_zero]
    · rw [pack_chi, constantCoeff_X]
    · rw [pack_leg, hs₀]
  have hinj : Function.Injective (fun v : P → K => fun i => directional v (F i)) := by
    intro v w h
    have he (i : P) : directional v (F i) = directional w (F i) := congrFun h i
    have hc : v 32 = w 32 := by
      simpa only [F, pack_chi, chi, directional_X] using he 32
    apply leg_directional_inj hs₁ v w _ hc
    · simpa only [F, pack_leg] using he 33
    · have hpair := mat_directional_inj hM x hx r hr v w
        (fun i => by simpa only [F, pack_uid] using he (uid i))
      intro i
      have hi := hpair i
      simp only [x, uvar, chi, map_add, directional_X, directional_mul, constantCoeff_X,
        map_mul, zero_mul, zero_add, mul_zero, add_zero, hc] at hi
      exact add_right_cancel hi
  obtain ⟨ψ, hψ⟩ := inverse_coords F hz hinj
  unfold F at hψ
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro i
    rw [uvar, hψ, pack_uid]
  · rw [chi, hψ, pack_chi]
  · rw [leg, hψ, pack_leg]

private def norm_scale (c : O K) : U → O K :=
  Sum.elim (fun _ => c) (fun _ => 1)

private theorem norm_scale_mixed (c : O K) (y : U → O K) :
    mixed (fun i => norm_scale c i * y i) = c * mixed y := by
  simp [mixed, norm_scale, Finset.mul_sum, mul_assoc]

private theorem norm_params {w t : O K} {m : ℕ}
    (h : (IsUnit w ∧ t ^ 2 = leg ^ m) ∨
      (m = 1 ∧ t = 1 ∧ constantCoeff w = 0 ∧ coeff (Finsupp.single 33 1) w ≠ 0)) :
    ∃ u s : O K, IsUnit u ∧ constantCoeff s = 0 ∧ coeff (Finsupp.single 33 1) s ≠ 0 ∧
      w * t ^ 2 = u * s ^ m := by
  rcases h with ⟨hw, ht⟩ | ⟨hm, ht, hw₀, hw₁⟩
  · exact ⟨w, leg, hw, constantCoeff_X _, by rw [coeff_index_single_self_X]; exact one_ne_zero,
      by rw [ht]⟩
  · exact ⟨1, w, isUnit_one, hw₀, hw₁, by simp [hm, ht]⟩

/-- Absorb the unit into the first member of every pair. If the remaining
coefficient vanishes simply along the last direction, use it as the last
coordinate instead. -/
theorem normalize {f t w : O K} {m : ℕ}
    {M : Matrix U U (O K)} (hM : IsUnit M.det) (b : U → O K)
    (hf : f = mixed (M.mulVec (fun i => uvar i + b i * (chi * t))) + w * (chi * t) ^ 2)
    (h : (IsUnit w ∧ t ^ 2 = leg ^ m) ∨
      (m = 1 ∧ t = 1 ∧ constantCoeff w = 0 ∧ coeff (Finsupp.single 33 1) w ≠ 0)) :
    ∃ (φ : O K ≃ₐ[K] O K) (u : O K), IsUnit u ∧
      φ f = u * (mixed uvar + chi ^ 2 * leg ^ m) := by
  obtain ⟨u, s, hu, hs₀, hs₁, hw⟩ := norm_params h
  let c : O K := ↑(hu.unit⁻¹)
  have huc : u * c = 1 := hu.unit.val_inv
  have hr : ∀ i, IsUnit (norm_scale c i) := by
    rintro (i | i)
    · exact (hu.unit⁻¹).isUnit
    · exact isUnit_one
  obtain ⟨ψ, hy, hc, hl⟩ := normalize_change hM b (norm_scale c) hr t s hs₀ hs₁
  let y := M.mulVec (fun i => uvar i + b i * (chi * t))
  have hm : ψ (mixed uvar) = c * mixed y := by
    rw [← norm_scale_mixed]
    unfold mixed
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hy, hy]
  have he : f = u * ψ (mixed uvar + chi ^ 2 * leg ^ m) := by
    change f = mixed y + w * (chi * t) ^ 2 at hf
    rw [map_add, map_mul, map_pow, map_pow, hc, hl, hm, mul_add, ← mul_assoc, huc, one_mul,
      hf, mul_pow]
    rw [show w * (chi ^ 2 * t ^ 2) = chi ^ 2 * (w * t ^ 2) by ring, hw]
    ring
  refine ⟨ψ.symm, ψ.symm u, hu.map ψ.symm, ?_⟩
  rw [he, map_mul, AlgEquiv.symm_apply_apply]

end EMF
