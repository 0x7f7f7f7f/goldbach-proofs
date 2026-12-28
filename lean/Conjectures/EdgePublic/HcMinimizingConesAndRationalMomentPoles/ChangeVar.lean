import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

noncomputable section
namespace ConeGF

private theorem moment_substitution {r : ℕ} (D q : ℕ) (w : N r) (μ : N r → ℝ)
    (s : ℝ) (t : ℝ) (ht : (q : ℝ) ^ (s / D) = t) :
    moment w D q μ s = fun n => μ n * t ^ wt w n := by
  subst t
  funext n
  unfold moment
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
  have h : L w D (X n) = (wt w n : ℝ) / D := by
    simp [L, wt, X]
  rw [h, show s * ((wt w n : ℝ) / D) = s / D * (wt w n : ℝ) by ring]

private theorem log_ratio_control {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    t * (Real.log R - Real.log t) ≤ R - t ∧
    R - t ≤ R * (Real.log R - Real.log t) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hR ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ht hR)
  rw [Real.log_div hR.ne' ht.ne'] at h₁
  rw [Real.log_div ht.ne' hR.ne'] at h₂
  have h₃ := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp h₁)
  have h₄ := (le_div_iff₀ hR).mp (le_sub_iff_add_le.mp h₂)
  constructor <;> linarith

private theorem compare_costs {C f x y A B : ℝ} (a : ℕ)
    (hC : 1 ≤ C) (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ A) (hA : x ≤ A * y) (hB : y ≤ B * x)
    (hu : f * y ^ a ≤ C) (hl : 1 ≤ C * f * y ^ a) :
    f * x ^ a ≤ max 1 (max (C * A ^ a) (C * B ^ a)) ∧
    1 ≤ max 1 (max (C * A ^ a) (C * B ^ a)) * f * x ^ a := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  constructor
  · calc
      f * x ^ a ≤ f * (A * y)^a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hA _) hf
      _ = f * y ^ a * A ^ a := by rw [mul_pow]; ring
      _ ≤ C * A ^ a := mul_le_mul_of_nonneg_right hu (pow_nonneg ha _)
      _ ≤ _ := le_max_of_le_right (le_max_left _ _)
  · calc
      1 ≤ C * f * y ^ a := hl
      _ ≤ C * f * (B * x) ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hB _) (mul_nonneg hC0 hf)
      _ = C * B ^ a * f * x ^ a := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hf)
        (pow_nonneg hx _)
theorem changevar : ∀ (r D q a : ℕ) (w : N r) (μ : N r → ℝ) (c : ℚ), 0 < D → 2 ≤ q → 0 < c →
 (∀ n, 0 ≤ μ n) → HasSum μ 1 → bounds w D q μ c a →
 let R := (q:ℝ)^((c:ℝ)/D)
 let F := fun t : ℝ => ∑' n, μ n * t^(wt w n)
 (∀ t : ℝ, 0 ≤ t → t < R → Summable (fun n => μ n * t^(wt w n))) ∧
 (∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, R-δ < t → t < R →
    F t * (R-t)^a ≤ C ∧ 1 ≤ C * F t * (R-t)^a) := by
  intro r D q a w μ c hD hq _hc hμ _hs hb R F
  obtain ⟨C, δ, hC, hδ, hb⟩ := hb
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq0 := zero_lt_one.trans hq'
  let t₀ := (q : ℝ) ^ (((c : ℝ) - δ/2) / D)
  let k := Real.log q / D
  have hk : 0 < k := div_pos (Real.log_pos hq') hD'
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos hq0 _
  have hsm : StrictMono (fun s : ℝ => (q : ℝ) ^ (s / D)) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt hq' (div_lt_div_of_pos_right h hD')
  have htR : t₀ < R := hsm (show (c : ℝ) - δ/2 < c by linarith)
  have hR : 0 < R := ht₀.trans htR
  have localBounds (t : ℝ) (hlo : t₀ ≤ t) (hhi : t < R) :
      Summable (fun n => μ n * t ^ wt w n) ∧
      F t * (R-t)^a ≤ max 1 (max (C * (R*k)^a) (C * ((t₀*k)⁻¹)^a)) ∧
      1 ≤ max 1 (max (C * (R*k)^a) (C * ((t₀*k)⁻¹)^a)) * F t * (R-t)^a := by
    have ht : 0 < t := ht₀.trans_le hlo
    let s := Real.logb q t * D
    have he : (q : ℝ) ^ (s / D) = t := by
      unfold s
      rw [mul_div_cancel_right₀ _ hD'.ne', Real.rpow_logb hq0 hq'.ne' ht]
    have hs₁ : (c : ℝ) - δ < s := by
      have hl : (c : ℝ) - δ/2 ≤ s := hsm.le_iff_le.mp (by
        change t₀ ≤ (q : ℝ) ^ (s / D)
        rw [he]
        exact hlo)
      linarith
    have hs₂ : s < (c : ℝ) := hsm.lt_iff_lt.mp (by
      change (q : ℝ) ^ (s / D) < R
      rwa [he])
    have hb' := hb s hs₁ hs₂
    rw [moment_substitution D q w μ s t he] at hb'
    have hpos : 0 ≤ F t :=
      tsum_nonneg fun n => mul_nonneg (hμ n) (pow_nonneg ht.le _)
    have hl : Real.log R - Real.log t = k * (c-s) := by
      unfold R k
      rw [← he, Real.log_rpow hq0, Real.log_rpow hq0]
      ring
    obtain ⟨hlow, hupp⟩ := log_ratio_control ht hR
    rw [hl, ← mul_assoc] at hlow hupp
    have hbot : (c:ℝ)-s ≤ (t₀*k)⁻¹ * (R-t) := by
      apply (le_inv_mul_iff₀ (mul_pos ht₀ hk)).mpr
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hk.le)
        (sub_nonneg.mpr hs₂.le)).trans hlow
    exact ⟨hb'.1, compare_costs a hC hpos (sub_nonneg.mpr hhi.le)
      (sub_nonneg.mpr hs₂.le) (mul_nonneg hR.le hk.le) hupp hbot hb'.2.1 hb'.2.2⟩
  constructor
  · intro t ht ht'
    rcases le_total t₀ t with h | h
    · exact (localBounds t h ht').1
    · exact Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hμ n) (pow_nonneg ht _))
        (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h _) (hμ n))
        (localBounds t₀ le_rfl htR).1
  · refine ⟨max 1 (max (C * (R*k)^a) (C * ((t₀*k)⁻¹)^a)), R-t₀,
      le_max_left _ _, sub_pos.mpr htR, ?_⟩
    intro t hlo hhi
    rw [sub_sub_cancel] at hlo
    exact (localBounds t hlo.le hhi).2

end ConeGF
