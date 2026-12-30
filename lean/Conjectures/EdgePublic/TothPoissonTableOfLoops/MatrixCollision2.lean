import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision

/-!
# Continuous-Time Matrix Collision Bounds (`Pkill - Psep` and `Pprod - Psep`)

Completes the two continuous-time collision bounds uniform in box size `M`:
1. `Pkill_sub_Psep_le`:
   `Pkill d r M β x.1 y.1 - Psep d r M β x y ≤ C * β^(-(r*d)/2) * R^(2 - d)`
2. `Pprod_sub_Psep_le`:
   `(∏ u, Pkill d 1 M β (toProd x.1 u) (toProd y.1 u)) - Psep d r M β x y ≤ C * β^(-(r*d)/2) * R^(2 - d)`
-/

namespace TothPTL

open Classical
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- Row sum of powers of a nonnegative matrix with `ℓ^∞` operator norm `≤ 1`. -/
lemma mat_pow_row_sum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnn : ∀ x y, 0 ≤ A x y) (hnorm : ‖A‖ ≤ 1) (k : ℕ) (a : ι) :
    ∑ z : ι, (A ^ k) a z ≤ 1 := by
  have hpow_le : ‖A ^ k‖ ≤ 1 := by
    cases k with
    | zero =>
      rw [pow_zero, Matrix.linfty_opNorm_def]
      have : ((Finset.univ : Finset ι).sup fun u => (∑ v, ‖(1 : Matrix ι ι ℝ) u v‖₊ : NNReal)) ≤ 1 :=
        Finset.sup_le fun u _ => by
          rw [Finset.sum_eq_single u (fun v _ hne => by simp [Matrix.one_apply_ne (Ne.symm hne)])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
      exact_mod_cast this
    | succ k' => exact (norm_pow_le' A (Nat.succ_pos k')).trans (pow_le_one₀ (norm_nonneg A) hnorm)
  have hle : ∑ z : ι, ‖(A ^ k) a z‖ ≤ ‖A ^ k‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (∑ v, ‖(A ^ k) a v‖₊ : NNReal) ≤
        (Finset.univ : Finset ι).sup (fun u => (∑ v, ‖(A ^ k) u v‖₊ : NNReal)) :=
      Finset.le_sup (f := fun u : ι => (∑ v, ‖(A ^ k) u v‖₊ : NNReal)) (Finset.mem_univ a)
    have hsup' : ((∑ v, ‖(A ^ k) a v‖₊ : NNReal) : ℝ) ≤
        (((Finset.univ : Finset ι).sup (fun u => (∑ v, ‖(A ^ k) u v‖₊ : NNReal)) : NNReal) : ℝ) := by
      exact_mod_cast hsup
    simpa [NNReal.coe_sum] using hsup'
  calc ∑ z : ι, (A ^ k) a z = ∑ z : ι, ‖(A ^ k) a z‖ :=
        Finset.sum_congr rfl fun z _ => (abs_of_nonneg (mat_pow_nonneg hnn k a z)).symm
    _ ≤ 1 := hle.trans hpow_le

private lemma QsepExtInt_nonneg (d r M : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : SM d r M) :
    0 ≤ QsepExtInt d r M Δ a b := by
  have hQsi_nn : ∀ x y : Ssep d r M, 0 ≤ QsepInt d r M Δ x y :=
    (discrete_step_pow_error (L := Lsep d r M) (fun _ _ => Lsep_off_nonneg d r M)
      (Lsep_row_sum_nonpos d r M) (N := ((boxEdges d M).card : ℝ))
      (Nat.cast_nonneg _) (Lsep_diag_ge_boxEdges d r M)).1 Δ hΔ
  unfold QsepExtInt
  split_ifs
  · exact hQsi_nn _ _
  · exact le_rfl
  · exact le_rfl

private lemma QsepExtInt_le_Qkill (d r M : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : SM d r M) :
    QsepExtInt d r M Δ a b ≤ Qkill d r M Δ a b := by
  have hQk_nn : ∀ x y : SM d r M, 0 ≤ Qkill d r M Δ x y :=
    (discrete_step_pow_error (L := Lkill d r M) (fun _ _ => Lkill_off_nonneg d r M)
      (Lkill_row_sum_nonpos d r M) (N := ((boxEdges d M).card : ℝ))
      (Nat.cast_nonneg _) (Lkill_diag_ge d r M)).1 Δ hΔ
  unfold QsepExtInt
  split_ifs with ha hb
  · unfold QsepInt Qkill
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      Lsep_eq_Lkill_on_Ssep d r M ⟨a, ha⟩ ⟨b, hb⟩]
    have hiff : ((⟨a, ha⟩ : Ssep d r M) = ⟨b, hb⟩) ↔ (a = b) := Subtype.ext_iff
    simp [hiff]
  · exact hQk_nn a b
  · exact hQk_nn a b

private lemma Qkill_exit_row_le (d r M : ℕ) {Δ : ℝ} (hΔ0 : 0 < Δ) (z : Ssep d r M) :
    (∑ w : SM d r M, (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w) ≤
      if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
      then ((2 * r * d : ℕ) : ℝ) * Δ else 0 := by
  let N_M : ℝ := ((boxEdges d M).card : ℝ)
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  by_cases hdist2 : ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
  · simp only [hdist2, ↓reduceIte]
    have hsum_le : (∑ w : SM d r M, (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w) ≤
        ∑ w ∈ Finset.univ.erase z.1, Qkill d r M Δ z.1 w := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z.1)]
      have hdiag0 : (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 z.1 = 0 := by
        rw [Matrix.sub_apply]
        have hq : QsepExtInt d r M Δ z.1 z.1 = QsepInt d r M Δ z z := by
          unfold QsepExtInt; split_ifs <;> first | rfl | exact absurd z.2 ‹_›
        rw [hq]; unfold Qkill QsepInt
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
          Lsep_eq_Lkill_on_Ssep d r M z z, sub_self]
      rw [hdiag0, zero_add]
      exact Finset.sum_le_sum fun w _ => by
        rw [Matrix.sub_apply]; linarith [QsepExtInt_nonneg d r M hΔ0.le z.1 w]
    have hoff_le : (∑ w ∈ Finset.univ.erase z.1, Qkill d r M Δ z.1 w) ≤ N_rw * Δ := by
      have h1 : ∀ w ∈ Finset.univ.erase z.1, Qkill d r M Δ z.1 w =
          Real.exp (-(N_M * Δ)) * Δ * Lkill d r M z.1 w := fun w hw => by
        have hne : z.1 ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
        unfold Qkill; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
          smul_eq_mul, mul_zero, zero_add]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have hL_off : (∑ w ∈ Finset.univ.erase z.1, Lkill d r M z.1 w) ≤ N_rw := by
        have hrow0 := Lkill_row_sum_nonpos d r M z.1
        have hdiag_z : Lkill d r M z.1 z.1 = -N_rw := by
          dsimp only [N_rw]; rw [← Lsep_eq_Lkill_on_Ssep d r M z z, Lsep_diag_eq]
        rw [← Finset.add_sum_erase Finset.univ (fun w => Lkill d r M z.1 w) (Finset.mem_univ z.1)] at hrow0
        linarith
      have hexp1 : Real.exp (-(N_M * Δ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hL_nn : 0 ≤ ∑ w ∈ Finset.univ.erase z.1, Lkill d r M z.1 w :=
        Finset.sum_nonneg fun w hw => Lkill_off_nonneg d r M (Ne.symm (Finset.mem_erase.mp hw).1)
      calc Real.exp (-(N_M * Δ)) * Δ * (∑ w ∈ Finset.univ.erase z.1, Lkill d r M z.1 w)
          ≤ 1 * Δ * N_rw := mul_le_mul (mul_le_mul_of_nonneg_right hexp1 hΔ0.le) hL_off hL_nn (by positivity)
        _ = N_rw * Δ := by ring
    exact hsum_le.trans hoff_le
  · simp only [hdist2, ↓reduceIte]
    have h3 : ∀ u v : Fin r, u ≠ v → 3 ≤ l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) := by
      intro u v huv
      have hge2 : 2 ≤ l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) := z.2 u v huv
      have hne2 : l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) ≠ 2 := fun h2 => hdist2 ⟨u, v, huv, h2⟩
      omega
    refine le_of_eq (Finset.sum_eq_zero fun w _ => ?_)
    by_cases hw : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (w.1 u).1 (w.1 v).1
    · rw [Matrix.sub_apply]
      have hq : QsepExtInt d r M Δ z.1 w = QsepInt d r M Δ z ⟨w, hw⟩ := by
        unfold QsepExtInt; split_ifs <;> first | rfl | exact absurd z.2 ‹_›
      rw [hq]; unfold Qkill QsepInt
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        Lsep_eq_Lkill_on_Ssep d r M z ⟨w, hw⟩]
      by_cases hzw : z.1 = w
      · have hzw' : z = ⟨w, hw⟩ := Subtype.ext hzw; simp [hzw']
      · have hzw' : z ≠ ⟨w, hw⟩ := fun h => hzw (congrArg Subtype.val h); simp [hzw, hzw']
    · rw [Matrix.sub_apply]
      have hq : QsepExtInt d r M Δ z.1 w = 0 := by
        unfold QsepExtInt; split_ifs <;> rfl
      rw [hq, sub_zero]
      have hne : z.1 ≠ w := fun heq => hw (heq ▸ z.2)
      unfold Qkill; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
        smul_eq_mul, mul_zero, zero_add]
      have hL0 : Lkill d r M z.1 w = 0 := by
        unfold Lkill; simp only [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun e _ => ?_
        unfold edgeMat; simp only [hne, ↓reduceIte, sub_zero]
        split_ifs with hin heq
        · exfalso; apply hw
          intro u v huv
          have hsw_eq : toXr w = swapXr e (toXrSep z) := by rw [← heq, toXr_ofXr]; rfl
          change 2 ≤ l1Dist ((toXr w).1 u) ((toXr w).1 v)
          rw [hsw_eq]; exact sep_after_single_swap h3 e u v huv
        · rfl
        · rfl
      rw [hL0, mul_zero, mul_zero]

private lemma Pkill_rem_bd {d r M : ℕ} {C₁ β : ℝ} (hC₁_pos : 0 < C₁) (hβ0 : 0 < β)
    (h24a : ∀ (x y : SM d r M) (t : ℝ), 0 ≤ t →
      Pkill d r M t x y ≤ C₁ * (1 + t) ^ (-(((r * d : ℕ) : ℝ) / 2)))
    {K₀ : ℕ} (hK₀_pos : 0 < (K₀ : ℝ)) (hβ_le_K₀ : β ≤ (K₀ : ℝ))
    {j : ℕ} (hj : j ∈ Finset.range K₀) (w b : SM d r M) :
    let N_M : ℝ := ((boxEdges d M).card : ℝ)
    let C_Qk : ℝ := N_M ^ 2 * ‖(1 : Matrix (SM d r M) (SM d r M) ℝ)‖ + N_M * ‖Lkill d r M‖ +
      ‖Lkill d r M‖ ^ 2 * Real.exp ‖Lkill d r M‖
    let D : ℝ := ((r * d : ℕ) : ℝ)
    (Qkill d r M (β / (2 * (K₀ : ℝ))) ^ (2 * K₀ - 1 - j)) w b ≤
      C₁ * (2 : ℝ) ^ (D / 2) * β ^ (-(D / 2)) + C_Qk * β ^ 2 / (K₀ : ℝ) := by
  intro N_M C_Qk D
  let Δ : ℝ := β / (2 * (K₀ : ℝ))
  have hΔ0 : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨_, _, hQk_err⟩ := discrete_step_pow_error (L := Lkill d r M)
    (fun _ _ => Lkill_off_nonneg d r M) (Lkill_row_sum_nonpos d r M) (N := N_M)
    (Nat.cast_nonneg _) (Lkill_diag_ge d r M)
  have hC_Qk_nn : 0 ≤ C_Qk := by positivity
  have hj' : j < K₀ := Finset.mem_range.mp hj
  let m : ℕ := 2 * K₀ - 1 - j
  have hm1 : 1 ≤ m := by omega
  have hm_ge : K₀ ≤ m := by omega
  let t_rem : ℝ := (m : ℝ) * Δ
  have ht_ge : β / 2 ≤ t_rem := by
    dsimp only [t_rem, Δ]
    calc β / 2 = (K₀ : ℝ) * (β / (2 * (K₀ : ℝ))) := by field_simp [hK₀_pos.ne']
      _ ≤ (m : ℝ) * (β / (2 * (K₀ : ℝ))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) hΔ0.le
  have ht_le_β : t_rem ≤ β := by
    dsimp only [t_rem, Δ]
    calc (m : ℝ) * (β / (2 * (K₀ : ℝ))) ≤ (2 * (K₀ : ℝ)) * (β / (2 * (K₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 * K₀ by omega)) hΔ0.le
      _ = β := by field_simp [hK₀_pos.ne']
  have ht_le_m : t_rem ≤ (m : ℝ) := by
    have h1 : t_rem ≤ (m : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg _)
    linarith
  have hΔ_m : t_rem / (m : ℝ) = Δ := by
    dsimp only [t_rem]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne']
  have herr := Matrix.norm_apply_le_linfty_opNorm (Qkill d r M Δ ^ m - Pkill d r M t_rem) w b
  rw [Matrix.sub_apply, Real.norm_eq_abs] at herr
  have herr2 := hQk_err m hm1 t_rem (by positivity) ht_le_m
  rw [hΔ_m] at herr2
  have herr3 : C_Qk * t_rem ^ 2 / (m : ℝ) ≤ C_Qk * β ^ 2 / (K₀ : ℝ) := by
    have hnum : C_Qk * t_rem ^ 2 ≤ C_Qk * β ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_le_β) hC_Qk_nn
    exact (div_le_div_of_nonneg_right hnum (Nat.cast_pos.mpr (by omega : 0 < m)).le).trans
      (div_le_div_of_nonneg_left (by positivity) hK₀_pos (by exact_mod_cast hm_ge))
  have hPbd : Pkill d r M t_rem w b ≤ C₁ * (2 : ℝ) ^ (D / 2) * β ^ (-(D / 2)) := by
    have h1 := h24a w b t_rem (by positivity)
    have h2 : (1 + t_rem) ^ (-(D / 2)) ≤ (β / 2) ^ (-(D / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
    have h3 : (β / 2) ^ (-(D / 2)) = (2 : ℝ) ^ (D / 2) * β ^ (-(D / 2)) := by
      rw [Real.div_rpow hβ0.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    calc Pkill d r M t_rem w b ≤ C₁ * (1 + t_rem) ^ (-(D / 2)) := h1
      _ ≤ C₁ * ((2 : ℝ) ^ (D / 2) * β ^ (-(D / 2))) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) hC₁_pos.le
      _ = C₁ * (2 : ℝ) ^ (D / 2) * β ^ (-(D / 2)) := by ring
  linarith [(abs_le.mp (herr.trans (herr2.trans herr3))).2]

private lemma Pkill_Qsi_vs_Qsr_pair_le {d r M : ℕ} (hd : 3 ≤ d) {CG : ℝ} (hCG_pos : 0 < CG)
    (hGreen : ∀ (M : ℕ) (x y : SM d 1 M) (R : ℕ), 4 ≤ R →
      R ≤ linfDistXr (toXr x) (toXr y) → ∀ (K : ℕ) (Δ : ℝ), 0 < Δ → Δ ≤ 1 / 2 →
      Δ * ∑ k ∈ Finset.range K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ CG * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)))
    {R : ℕ} (hR8 : 8 ≤ R) {a : Ssep d r M}
    (haR : ∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep a).1 u) ((toXrSep a).1 v))
    {u₀ v₀ : Fin r} (huv : u₀ ≠ v₀) {β : ℝ} (hβ : 1 ≤ β)
    {K₀ : ℕ} (hK₀_npos : 0 < K₀) (hβ_le_K₀ : β ≤ (K₀ : ℝ)) :
    let N_M : ℝ := ((boxEdges d M).card : ℝ)
    let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
    let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
    let C_Qsi : ℝ := N_M ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_M * ‖Lsep d r M‖ +
      ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
    let C_Qsr : ℝ := N_rw ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_rw * ‖Lsep d r M‖ +
      ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
    let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ + N_1 * ‖Lkill d 1 (M + 2)‖ +
      ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
    let cardSep : ℝ := ((Finset.univ : Finset (Ssep d r M)).card : ℝ)
    let cardδ : ℝ := ((5 ^ d : ℕ) : ℝ)
    let Δ : ℝ := β / (2 * (K₀ : ℝ))
    Δ * ∑ j ∈ Finset.range K₀,
      ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
        (QsepInt d r M Δ ^ j) a z ≤
      cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      (β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 + β * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by
  intro N_M N_rw N_1 C_Qsi C_Qsr C_Q1 cardSep cardδ Δ
  have hβ0 : 0 < β := by linarith
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_npos
  have hΔ0 : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hK₀Δ : (K₀ : ℝ) * Δ = β / 2 := by dsimp only [Δ]; field_simp [hK₀_pos.ne']
  obtain ⟨_, _, hQsi_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_M)
    (Nat.cast_nonneg _) (Lsep_diag_ge_boxEdges d r M)
  obtain ⟨_, _, hQsr_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_rw)
    (Nat.cast_nonneg _) (Lsep_diag_ge_rw d r M)
  have hC_Qsi_nn : 0 ≤ C_Qsi := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hC_Qsr_nn : 0 ≤ C_Qsr := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hQdiff_nn : 0 ≤ (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) :=
    div_nonneg (mul_nonneg (add_nonneg hC_Qsi_nn hC_Qsr_nn) (sq_nonneg _)) hK₀_pos.le
  have hQsi_vs_Qsr : ∀ j ∈ Finset.range K₀, ∀ z : Ssep d r M,
      (QsepInt d r M Δ ^ j) a z ≤ (QsepRW d r M Δ ^ j) a z + (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) := by
    intro j hj z
    cases j with
    | zero => simp only [pow_zero]; linarith
    | succ k =>
      have hk_lt : k + 1 < K₀ := Finset.mem_range.mp hj
      let tj : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
      have htj_le : tj ≤ ((k + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg (k + 1)); linarith
      have hΔ_j : tj / ((k + 1 : ℕ) : ℝ) = Δ := by
        dsimp only [tj]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos k)).ne']
      have hbound_j : ∀ (C' : ℝ), 0 ≤ C' → C' * tj ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ C' * β ^ 2 / (K₀ : ℝ) := fun C' hC' => by
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have h1 : tj ^ 2 / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Δ ^ 2 := by
          dsimp only [tj]; field_simp [hk_pos.ne']
        have h2 : ((k + 1 : ℕ) : ℝ) * Δ ^ 2 ≤ (K₀ : ℝ) * (β / (2 * (K₀ : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) (sq_nonneg _)
        have h3 : (K₀ : ℝ) * (β / (2 * (K₀ : ℝ))) ^ 2 ≤ β ^ 2 / (K₀ : ℝ) := by
          rw [div_pow, mul_pow]
          have : (K₀ : ℝ) * (β ^ 2 / (2 ^ 2 * (K₀ : ℝ) ^ 2)) = β ^ 2 / (4 * (K₀ : ℝ)) := by
            field_simp [hK₀_pos.ne']; ring
          rw [this]; exact div_le_div_of_nonneg_left (sq_nonneg _) hK₀_pos (by linarith)
        rw [mul_div_assoc, h1]
        exact (mul_le_mul_of_nonneg_left (h2.trans h3) hC').trans_eq (mul_div_assoc _ _ _).symm
      have e1 := Matrix.norm_apply_le_linfty_opNorm (QsepInt d r M Δ ^ (k + 1) - Psep d r M tj) a z
      have e2 := Matrix.norm_apply_le_linfty_opNorm (QsepRW d r M Δ ^ (k + 1) - Psep d r M tj) a z
      rw [Matrix.sub_apply, Real.norm_eq_abs] at e1 e2
      have e1' := hQsi_err (k + 1) (Nat.succ_pos k) tj (by positivity) htj_le
      have e2' := hQsr_err (k + 1) (Nat.succ_pos k) tj (by positivity) htj_le
      rw [hΔ_j] at e1' e2'
      have b1 := abs_le.mp (e1.trans (e1'.trans (hbound_j C_Qsi hC_Qsi_nn)))
      have b2 := abs_le.mp (e2.trans (e2'.trans (hbound_j C_Qsr hC_Qsr_nn)))
      have : C_Qsi * β ^ 2 / (K₀ : ℝ) + C_Qsr * β ^ 2 / (K₀ : ℝ) = (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) := by ring
      linarith
  have hstepA : Δ * ∑ j ∈ Finset.range K₀,
      ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
        (QsepInt d r M Δ ^ j) a z ≤
      (Δ * ∑ j ∈ Finset.range K₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepRW d r M Δ ^ j) a z) +
      β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) := by
    have hinner : ∀ j ∈ Finset.range K₀,
        (∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepInt d r M Δ ^ j) a z) ≤
        (∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepRW d r M Δ ^ j) a z) + cardSep * ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ)) := fun j hj => by
      calc _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            ((QsepRW d r M Δ ^ j) a z + (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ)) :=
            Finset.sum_le_sum fun z _ => hQsi_vs_Qsr j hj z
        _ = (∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepRW d r M Δ ^ j) a z) +
            ((Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2)).card : ℝ) *
              ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have hcle : ((Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2)).card : ℝ) ≤ cardSep := by
              dsimp only [cardSep]
              exact Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcle hQdiff_nn)
    calc Δ * ∑ j ∈ Finset.range K₀, _
        ≤ Δ * ∑ j ∈ Finset.range K₀, ((∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepRW d r M Δ ^ j) a z) + cardSep * ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hΔ0.le
      _ = (Δ * ∑ j ∈ Finset.range K₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepRW d r M Δ ^ j) a z) +
          ((K₀ : ℝ) * Δ) * (cardSep * ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]; ring
      _ ≤ _ := by
          rw [hK₀Δ]
          have hnn : 0 ≤ cardSep * ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg _) hQdiff_nn
          have := mul_le_mul_of_nonneg_right (by linarith : β / 2 ≤ β) hnn
          linarith [show β * (cardSep * ((C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ))) =
            β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) by ring]
  have hstepB := QsepRW_pair_green_sum_le hd hCG_pos hGreen hR8 haR huv hβ hK₀_npos hβ_le_K₀
  have hadd : β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 / (K₀ : ℝ) + β * cardδ * C_Q1 * β ^ 2 / (K₀ : ℝ) =
      (β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 + β * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by ring
  linarith

private def PkillHalfErr (d r M : ℕ) (C₁ β : ℝ) : ℝ :=
  let D : ℝ := ((r * d : ℕ) : ℝ)
  let C₁' : ℝ := C₁ * (2 : ℝ) ^ (D / 2)
  let N_M : ℝ := ((boxEdges d M).card : ℝ)
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
  let C_Qk : ℝ := N_M ^ 2 * ‖(1 : Matrix (SM d r M) (SM d r M) ℝ)‖ + N_M * ‖Lkill d r M‖ +
    ‖Lkill d r M‖ ^ 2 * Real.exp ‖Lkill d r M‖
  let C_Qsi : ℝ := N_M ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_M * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let C_Qsr : ℝ := N_rw ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_rw * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ + N_1 * ‖Lkill d 1 (M + 2)‖ +
    ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
  let cardSep : ℝ := ((Finset.univ : Finset (Ssep d r M)).card : ℝ)
  let cardδ : ℝ := ((5 ^ d : ℕ) : ℝ)
  (C_Qk * β ^ 2) * (N_rw * β) +
    C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardSep * (C_Qsi + C_Qsr) * β ^ 2 +
    C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2

private lemma Pkill_half_sum_le {d r M : ℕ} (hd : 3 ≤ d) {C₁ CG : ℝ} (hC₁_pos : 0 < C₁) (hCG_pos : 0 < CG)
    (h24a : ∀ (x y : SM d r M) (t : ℝ), 0 ≤ t →
      Pkill d r M t x y ≤ C₁ * (1 + t) ^ (-(((r * d : ℕ) : ℝ) / 2)))
    (hGreen : ∀ (M : ℕ) (x y : SM d 1 M) (R : ℕ), 4 ≤ R →
      R ≤ linfDistXr (toXr x) (toXr y) → ∀ (K : ℕ) (Δ : ℝ), 0 < Δ → Δ ≤ 1 / 2 →
      Δ * ∑ k ∈ Finset.range K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ CG * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)))
    {R : ℕ} (hR8 : 8 ≤ R) {a b : Ssep d r M}
    (haR : ∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep a).1 u) ((toXrSep a).1 v))
    {β : ℝ} (hβ : 1 ≤ β) {K₀ : ℕ} (hK₀_npos : 0 < K₀) (hβ_le_K₀ : β ≤ (K₀ : ℝ)) :
    (∑ j ∈ Finset.range K₀, (QsepExtInt d r M (β / (2 * (K₀ : ℝ))) ^ j *
      (Qkill d r M (β / (2 * (K₀ : ℝ))) - QsepExtInt d r M (β / (2 * (K₀ : ℝ)))) *
      Qkill d r M (β / (2 * (K₀ : ℝ))) ^ (2 * K₀ - 1 - j)) a.1 b.1) ≤
      (C₁ * (2 : ℝ) ^ (((r * d : ℕ) : ℝ) / 2)) * ((2 * r * d : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) *
        ((5 ^ d : ℕ) : ℝ) * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
        β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      PkillHalfErr d r M C₁ β / (K₀ : ℝ) := by
  let D : ℝ := ((r * d : ℕ) : ℝ)
  let C₁' : ℝ := C₁ * (2 : ℝ) ^ (D / 2)
  let N_M : ℝ := ((boxEdges d M).card : ℝ)
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
  let C_Qk : ℝ := N_M ^ 2 * ‖(1 : Matrix (SM d r M) (SM d r M) ℝ)‖ + N_M * ‖Lkill d r M‖ +
    ‖Lkill d r M‖ ^ 2 * Real.exp ‖Lkill d r M‖
  let C_Qsi : ℝ := N_M ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_M * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let C_Qsr : ℝ := N_rw ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_rw * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ + N_1 * ‖Lkill d 1 (M + 2)‖ +
    ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
  let cardSep : ℝ := ((Finset.univ : Finset (Ssep d r M)).card : ℝ)
  let cardδ : ℝ := ((5 ^ d : ℕ) : ℝ)
  let Δ : ℝ := β / (2 * (K₀ : ℝ))
  change (∑ j ∈ Finset.range K₀, (QsepExtInt d r M Δ ^ j * (Qkill d r M Δ - QsepExtInt d r M Δ) *
      Qkill d r M Δ ^ (2 * K₀ - 1 - j)) a.1 b.1) ≤
      C₁' * N_rw * ((r * r : ℕ) : ℝ) * cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
        β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      PkillHalfErr d r M C₁ β / (K₀ : ℝ)
  have hPerr : PkillHalfErr d r M C₁ β =
      (C_Qk * β ^ 2) * (N_rw * β) +
      C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardSep * (C_Qsi + C_Qsr) * β ^ 2 +
      C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2 := rfl
  rw [hPerr]
  have hβ0 : 0 < β := by linarith
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_npos
  have hΔ0 : 0 < Δ := by positivity
  have hK₀Δ : (K₀ : ℝ) * Δ = β / 2 := by dsimp only [Δ]; field_simp [hK₀_pos.ne']
  obtain ⟨hQsi_nn, hQsi_norm, _⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_M)
    (Nat.cast_nonneg _) (Lsep_diag_ge_boxEdges d r M)
  have hrow_Qsi : ∀ j : ℕ, ∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z ≤ 1 := fun j =>
    mat_pow_row_sum_le_one (hQsi_nn Δ hΔ0.le) (hQsi_norm Δ hΔ0.le) j a
  have hsplit_j : ∀ j ∈ Finset.range K₀,
      (QsepExtInt d r M Δ ^ j * (Qkill d r M Δ - QsepExtInt d r M Δ) *
        Qkill d r M Δ ^ (2 * K₀ - 1 - j)) a.1 b.1 ≤
      (C_Qk * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ) +
      C₁' * β ^ (-(D / 2)) * (N_rw * Δ) *
        ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepInt d r M Δ ^ j) a z := by
    intro j hj
    have hterm1 : (QsepExtInt d r M Δ ^ j * (Qkill d r M Δ - QsepExtInt d r M Δ) *
        Qkill d r M Δ ^ (2 * K₀ - 1 - j)) a.1 b.1 ≤
        (C₁' * β ^ (-(D / 2)) + C_Qk * β ^ 2 / (K₀ : ℝ)) *
          ∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z *
            ∑ w : SM d r M, (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      have hflt : (∑ w : SM d r M, ∑ z : SM d r M,
          (QsepExtInt d r M Δ ^ j) a.1 z * (Qkill d r M Δ - QsepExtInt d r M Δ) z w *
            (Qkill d r M Δ ^ (2 * K₀ - 1 - j)) w b.1) =
          ∑ z : Ssep d r M, ∑ w : SM d r M,
            (QsepInt d r M Δ ^ j) a z * (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w *
              (Qkill d r M Δ ^ (2 * K₀ - 1 - j)) w b.1 := by
        rw [Finset.sum_comm]
        have hsub : (∑ z : SM d r M, ∑ w : SM d r M,
            (QsepExtInt d r M Δ ^ j) a.1 z * (Qkill d r M Δ - QsepExtInt d r M Δ) z w *
              (Qkill d r M Δ ^ (2 * K₀ - 1 - j)) w b.1) =
            ∑ z ∈ Finset.univ.filter (fun z : SM d r M => ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u).1 (z.1 v).1),
              ∑ w : SM d r M, (QsepExtInt d r M Δ ^ j) a.1 z * (Qkill d r M Δ - QsepExtInt d r M Δ) z w *
                (Qkill d r M Δ ^ (2 * K₀ - 1 - j)) w b.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with hz
          · rfl
          · exact Finset.sum_eq_zero fun w _ => by
              simp only [QsepExtInt_pow, hz, ↓reduceDIte, zero_mul]
        rw [hsub]
        refine Finset.sum_bij (fun z hz => (⟨z, (Finset.mem_filter.mp hz).2⟩ : Ssep d r M))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h' => congrArg Subtype.val h')
          (fun s _ => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
          (fun z hz => Finset.sum_congr rfl fun w _ => by
            have hz' := (Finset.mem_filter.mp hz).2
            rw [QsepExtInt_pow]; split_ifs; rfl)
      rw [hflt]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
      have h1 : 0 ≤ (QsepInt d r M Δ ^ j) a z := mat_pow_nonneg (hQsi_nn Δ hΔ0.le) j a z
      have h2 : 0 ≤ (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w :=
        sub_nonneg.mpr (QsepExtInt_le_Qkill d r M hΔ0.le z.1 w)
      have hrem := Pkill_rem_bd hC₁_pos hβ0 h24a hK₀_pos hβ_le_K₀ hj w b.1
      calc (QsepInt d r M Δ ^ j) a z * (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w *
            (Qkill d r M Δ ^ (2 * K₀ - 1 - j)) w b.1
          ≤ (QsepInt d r M Δ ^ j) a z * (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w *
            (C₁' * β ^ (-(D / 2)) + C_Qk * β ^ 2 / (K₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem (mul_nonneg h1 h2)
        _ = (C₁' * β ^ (-(D / 2)) + C_Qk * β ^ 2 / (K₀ : ℝ)) *
            ((QsepInt d r M Δ ^ j) a z * (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w) := by ring
    have htot_le : (∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z *
          ∑ w : SM d r M, (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w) ≤ N_rw * Δ := by
      calc _ ≤ ∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z * (N_rw * Δ) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              ((Qkill_exit_row_le d r M hΔ0 z).trans (by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) hΔ0.le]))
              (mat_pow_nonneg (hQsi_nn Δ hΔ0.le) j a z)
        _ = (∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z) * (N_rw * Δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (N_rw * Δ) := mul_le_mul_of_nonneg_right (hrow_Qsi j) (by positivity)
        _ = N_rw * Δ := one_mul _
    have hterm2 : (∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z *
          ∑ w : SM d r M, (Qkill d r M Δ - QsepExtInt d r M Δ) z.1 w) ≤
        (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepInt d r M Δ ^ j) a z := by
      calc _ ≤ ∑ z : Ssep d r M, (QsepInt d r M Δ ^ j) a z *
            (if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
             then N_rw * Δ else 0) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Qkill_exit_row_le d r M hΔ0 z)
            (mat_pow_nonneg (hQsi_nn Δ hΔ0.le) j a z)
        _ ≤ ∑ z : Ssep d r M, (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            if l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2 then (QsepInt d r M Δ ^ j) a z else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hz_nn : 0 ≤ (QsepInt d r M Δ ^ j) a z := mat_pow_nonneg (hQsi_nn Δ hΔ0.le) j a z
          split_ifs with hex
          · obtain ⟨u₀, v₀, huv, h2⟩ := hex
            rw [mul_comm ((QsepInt d r M Δ ^ j) a z)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin r =>
              ∑ v ∈ Finset.univ.erase u, if l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) = 2 then (QsepInt d r M Δ ^ j) a z else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ u₀))
            refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin r =>
              if l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v) = 2 then (QsepInt d r M Δ ^ j) a z else 0)
              (fun _ _ => by split_ifs <;> linarith) (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v₀⟩))
            simp [h2]
          · rw [mul_zero]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        _ = (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepInt d r M Δ ^ j) a z := by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₀ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v₀ _ => (Finset.sum_filter _ _).symm
    have hC_Qk_nn : 0 ≤ C_Qk := by
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
        (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hterm2
      (mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (D / 2)))
        (Real.rpow_nonneg hβ0.le (-(D / 2))))
    have h2 := mul_le_mul_of_nonneg_left htot_le (div_nonneg (mul_nonneg hC_Qk_nn (sq_nonneg β)) hK₀_pos.le)
    linarith
  have hsum_all := Finset.sum_le_sum hsplit_j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
  have hC_Qk_nn : 0 ≤ C_Qk := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hfirst_le : (K₀ : ℝ) * ((C_Qk * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ)) ≤
      (C_Qk * β ^ 2) * (N_rw * β) / (K₀ : ℝ) := by
    have heq : (K₀ : ℝ) * ((C_Qk * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ)) =
        ((K₀ : ℝ) * Δ) * ((C_Qk * β ^ 2) * N_rw / (K₀ : ℝ)) := by ring
    rw [heq, hK₀Δ]
    have hnn : 0 ≤ (C_Qk * β ^ 2) * N_rw / (K₀ : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg hC_Qk_nn (sq_nonneg _)) (Nat.cast_nonneg _)) hK₀_pos.le
    have := mul_le_mul_of_nonneg_right (by linarith : β / 2 ≤ β) hnn
    linarith [show β * ((C_Qk * β ^ 2) * N_rw / (K₀ : ℝ)) = (C_Qk * β ^ 2) * (N_rw * β) / (K₀ : ℝ) by ring]
  have hswap_sum : (∑ j ∈ Finset.range K₀, C₁' * β ^ (-(D / 2)) * (N_rw * Δ) *
      ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepInt d r M Δ ^ j) a z) =
      C₁' * β ^ (-(D / 2)) * N_rw *
        ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          (Δ * ∑ j ∈ Finset.range K₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepInt d r M Δ ^ j) a z) := by
    have h1 : ∀ j ∈ Finset.range K₀,
        C₁' * β ^ (-(D / 2)) * (N_rw * Δ) *
          ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepInt d r M Δ ^ j) a z =
        (C₁' * β ^ (-(D / 2)) * N_rw) *
          (Δ * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepInt d r M Δ ^ j) a z) := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u₀ _ => Finset.sum_comm
  have hpairs_le : (∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
      (Δ * ∑ j ∈ Finset.range K₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepInt d r M Δ ^ j) a z)) ≤
      ((r * r : ℕ) : ℝ) * (cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
        (β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 + β * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ)) := by
    let Bpair : ℝ := cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      (β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 + β * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ)
    have hC_Qsi_nn : 0 ≤ C_Qsi := by
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
        (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    have hC_Qsr_nn : 0 ≤ C_Qsr := by
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
        (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    have hC_Q1_nn : 0 ≤ C_Q1 := by
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
        (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    have hB_nn : 0 ≤ Bpair := by
      exact add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCG_pos.le) (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (div_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le (Nat.cast_nonneg _)) (add_nonneg hC_Qsi_nn hC_Qsr_nn)) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le (Nat.cast_nonneg _)) hC_Q1_nn) (sq_nonneg _))) hK₀_pos.le)
    calc _ ≤ ∑ u₀ : Fin r, ∑ _v₀ ∈ Finset.univ.erase u₀, Bpair :=
          Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun v₀ hv₀ =>
            Pkill_Qsi_vs_Qsr_pair_le hd hCG_pos hGreen hR8 haR
              (Ne.symm (Finset.mem_erase.mp hv₀).1) hβ hK₀_npos hβ_le_K₀
      _ = (∑ u₀ : Fin r, ((Finset.univ.erase u₀).card : ℝ)) * Bpair := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ ((r * r : ℕ) : ℝ) * Bpair := by
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          have hle : ∑ u₀ : Fin r, (Finset.univ.erase u₀).card ≤ r * r := by
            calc ∑ u₀ : Fin r, (Finset.univ.erase u₀).card
                ≤ ∑ _u₀ : Fin r, (Finset.univ : Finset (Fin r)).card :=
                  Finset.sum_le_sum fun u₀ _ => Finset.card_le_card (Finset.erase_subset _ _)
              _ = r * r := by simp
          exact_mod_cast hle
  have hsecond_le := mul_le_mul_of_nonneg_left hpairs_le (by positivity : 0 ≤ C₁' * β ^ (-(D / 2)) * N_rw)
  rw [hswap_sum] at hsum_all
  have halg : C₁' * β ^ (-(D / 2)) * N_rw *
      (((r * r : ℕ) : ℝ) * (cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
        (β * cardSep * (C_Qsi + C_Qsr) * β ^ 2 + β * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ))) =
      C₁' * N_rw * ((r * r : ℕ) : ℝ) * cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
        β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      (C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardSep * (C_Qsi + C_Qsr) * β ^ 2 +
        C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by
    ring
  have hadd_div : (C_Qk * β ^ 2) * (N_rw * β) / (K₀ : ℝ) +
      (C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardSep * (C_Qsi + C_Qsr) * β ^ 2 +
        C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) =
      ((C_Qk * β ^ 2) * (N_rw * β) +
        C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardSep * (C_Qsi + C_Qsr) * β ^ 2 +
        C₁' * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by ring
  linarith

/-- **Continuous-time interchange collision bound (`Pkill - Psep`)**:
for `d ≥ 3, r ≥ 2`, `β ≥ 1`, and `R ≥ 8` with `x, y` both `R`-separated in `ℓ^∞`,
`Pkill d r M β x.1 y.1 - Psep d r M β x y ≤ C * β^(-(r*d)/2) * R^(2 - d)` (uniform in `M`). -/
theorem Pkill_sub_Psep_le (d r : ℕ) (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x y : Ssep d r M) (R : ℕ), 8 ≤ R →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep x).1 u) ((toXrSep x).1 v)) →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep y).1 u) ((toXrSep y).1 v)) →
      ∀ β : ℝ, 1 ≤ β →
        Pkill d r M β x.1 y.1 - Psep d r M β x y ≤
          C * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, h24a⟩ := Pkill_on_diag_bound d r hd (by omega)
  obtain ⟨CG, hCG_pos, hGreen⟩ := Pkill_one_green_sum_bound d hd
  let D : ℝ := ((r * d : ℕ) : ℝ)
  let C₁' : ℝ := C₁ * (2 : ℝ) ^ (D / 2)
  let C : ℝ := 2 * C₁' * ((2 * r * d : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) * ((5 ^ d : ℕ) : ℝ) *
    CG * (3 : ℝ) ^ ((d : ℝ) - 2)
  have hC_pos : 0 < C := by
    have h2rd : (0 : ℝ) < ((2 * r * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hrr : (0 : ℝ) < ((r * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have h5d : (0 : ℝ) < ((5 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    positivity
  refine ⟨C, hC_pos, fun M x y R hR8 hxR hyR β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  let N_M : ℝ := ((boxEdges d M).card : ℝ)
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
  obtain ⟨_, _, hQk_err⟩ := discrete_step_pow_error (L := Lkill d r M)
    (fun _ _ => Lkill_off_nonneg d r M) (Lkill_row_sum_nonpos d r M) (N := N_M)
    (Nat.cast_nonneg _) (Lkill_diag_ge d r M)
  obtain ⟨_, _, hQsi_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_M)
    (Nat.cast_nonneg _) (Lsep_diag_ge_boxEdges d r M)
  let C_Qk : ℝ := N_M ^ 2 * ‖(1 : Matrix (SM d r M) (SM d r M) ℝ)‖ + N_M * ‖Lkill d r M‖ +
    ‖Lkill d r M‖ ^ 2 * Real.exp ‖Lkill d r M‖
  let C_Qsi : ℝ := N_M ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_M * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let Cerr : ℝ := (C_Qk + C_Qsi) * β ^ 2 + 2 * PkillHalfErr d r M C₁ β
  refine le_of_le_add_div_eventually (Kmin := Nat.ceil β + 1) (C := Cerr) fun K₀ hK₀ => ?_
  have hK₀_npos : 0 < K₀ := by omega
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_npos
  have hβ_le_K₀ : β ≤ (K₀ : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ K₀ by omega))
  let Δ : ℝ := β / (2 * (K₀ : ℝ))
  have hΔ0 : 0 < Δ := by positivity
  have h2K₀_ge : 1 ≤ 2 * K₀ := by omega
  have hβ_le_2K₀ : β ≤ ((2 * K₀ : ℕ) : ℝ) := by push_cast; linarith
  have hΔ_eq : β / ((2 * K₀ : ℕ) : ℝ) = Δ := by dsimp only [Δ]; push_cast; rfl
  have hC_Qk_nn : 0 ≤ C_Qk := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hC_Qsi_nn : 0 ≤ C_Qsi := by
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hdiff_Qk : |Pkill d r M β x.1 y.1 - (Qkill d r M Δ ^ (2 * K₀)) x.1 y.1| ≤ C_Qk * β ^ 2 / (K₀ : ℝ) := by
    have h1 := Matrix.norm_apply_le_linfty_opNorm (Qkill d r M Δ ^ (2 * K₀) - Pkill d r M β) x.1 y.1
    rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := hQk_err (2 * K₀) h2K₀_ge β hβ0.le hβ_le_2K₀
    rw [hΔ_eq] at h2
    refine h1.trans (h2.trans ?_)
    push_cast; exact div_le_div_of_nonneg_left (mul_nonneg hC_Qk_nn (sq_nonneg _)) hK₀_pos (by linarith)
  have hdiff_Qsi : |Psep d r M β x y - (QsepInt d r M Δ ^ (2 * K₀)) x y| ≤ C_Qsi * β ^ 2 / (K₀ : ℝ) := by
    have h1 := Matrix.norm_apply_le_linfty_opNorm (QsepInt d r M Δ ^ (2 * K₀) - Psep d r M β) x y
    rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := hQsi_err (2 * K₀) h2K₀_ge β hβ0.le hβ_le_2K₀
    rw [hΔ_eq] at h2
    refine h1.trans (h2.trans ?_)
    push_cast; exact div_le_div_of_nonneg_left (mul_nonneg hC_Qsi_nn (sq_nonneg _)) hK₀_pos (by linarith)
  have hQkill_symm : ∀ a b : SM d r M, Qkill d r M Δ a b = Qkill d r M Δ b a := fun a b => by
    unfold Qkill; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm (a := a) (b := b), Lkill_symm d r M a b]
  have hQsepE_symm : ∀ a b : SM d r M, QsepExtInt d r M Δ a b = QsepExtInt d r M Δ b a := fun a b => by
    unfold QsepExtInt
    split_ifs <;> first
      | rfl
      | (unfold QsepInt; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
          eq_comm (a := (⟨a, ‹_›⟩ : Ssep d r M)), Lsep_symm d r M])
  have hhalf := mat_pow_two_mul_sub_le hQkill_symm hQsepE_symm
    (QsepExtInt_nonneg d r M hΔ0.le) (QsepExtInt_le_Qkill d r M hΔ0.le) K₀ x.1 y.1
  rw [Matrix.sub_apply, QsepExtInt_pow] at hhalf
  have hQsep_y : (if hw : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (y.1.1 u).1 (y.1.1 v).1
      then (QsepInt d r M Δ ^ (2 * K₀)) x ⟨y.1, hw⟩ else 0) = (QsepInt d r M Δ ^ (2 * K₀)) x y := by
    split_ifs <;> first | rfl | exact absurd y.2 ‹_›
  rw [hQsep_y] at hhalf
  have hFx := Pkill_half_sum_le hd hC₁_pos hCG_pos (h24a M) hGreen hR8 (b := y) hxR hβ hK₀_npos hβ_le_K₀
  have hFy := Pkill_half_sum_le hd hC₁_pos hCG_pos (h24a M) hGreen hR8 (b := x) hyR hβ hK₀_npos hβ_le_K₀
  have hdQk := (abs_le.mp hdiff_Qk).2
  have hdQsi := (abs_le.mp hdiff_Qsi).1
  have hC_eq : 2 * (C₁' * ((2 * r * d : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) * ((5 ^ d : ℕ) : ℝ) * CG *
      (3 : ℝ) ^ ((d : ℝ) - 2) * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ))) =
      C * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by dsimp only [C]; ring
  have hCerr_eq : C_Qk * β ^ 2 / (K₀ : ℝ) + C_Qsi * β ^ 2 / (K₀ : ℝ) +
      2 * (PkillHalfErr d r M C₁ β / (K₀ : ℝ)) = Cerr / (K₀ : ℝ) := by dsimp only [Cerr]; ring
  have hsum_F := add_le_add hFx hFy
  have hmain_sub : (Qkill d r M Δ ^ (2 * K₀)) x.1 y.1 - (QsepInt d r M Δ ^ (2 * K₀)) x y ≤
      C * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) + 2 * (PkillHalfErr d r M C₁ β / (K₀ : ℝ)) := by
    calc (Qkill d r M Δ ^ (2 * K₀)) x.1 y.1 - (QsepInt d r M Δ ^ (2 * K₀)) x y
        ≤ _ := hhalf
      _ ≤ _ := hsum_F
      _ = _ := by rw [← two_mul, mul_add, hC_eq]
  calc Pkill d r M β x.1 y.1 - Psep d r M β x y
      = (Pkill d r M β x.1 y.1 - (Qkill d r M Δ ^ (2 * K₀)) x.1 y.1) +
        ((QsepInt d r M Δ ^ (2 * K₀)) x y - Psep d r M β x y) +
        ((Qkill d r M Δ ^ (2 * K₀)) x.1 y.1 - (QsepInt d r M Δ ^ (2 * K₀)) x y) := by ring
    _ ≤ C_Qk * β ^ 2 / (K₀ : ℝ) + C_Qsi * β ^ 2 / (K₀ : ℝ) +
        (C * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) + 2 * (PkillHalfErr d r M C₁ β / (K₀ : ℝ))) := by
        exact add_le_add (add_le_add hdQk (by linarith)) hmain_sub
    _ = C * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) + Cerr / (K₀ : ℝ) := by
        rw [← hCerr_eq]; ring

/-! ## Independent-RW Collision Bound (`Pprod - Psep`) -/

private lemma QsepExtRW_nonneg (d r M : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : SProd d r M) :
    0 ≤ QsepExtRW d r M Δ a b := by
  have hQsr_nn : ∀ x y : Ssep d r M, 0 ≤ QsepRW d r M Δ x y :=
    (discrete_step_pow_error (L := Lsep d r M) (fun _ _ => Lsep_off_nonneg d r M)
      (Lsep_row_sum_nonpos d r M) (N := ((2 * r * d : ℕ) : ℝ))
      (Nat.cast_nonneg _) (Lsep_diag_ge_rw d r M)).1 Δ hΔ
  unfold QsepExtRW
  split_ifs
  · exact hQsr_nn _ _
  · exact le_rfl
  · exact le_rfl

private lemma QsepExtRW_le_Qprod (d r M : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : SProd d r M) :
    QsepExtRW d r M Δ a b ≤ Qprod d r M Δ a b := by
  unfold QsepExtRW
  split_ifs with ha hb
  · have := QsepRW_le_Qprod_on_Ssep d r M hΔ (ofSepProd a ha) (ofSepProd b hb)
    rwa [toProd_ofSepProd a ha, toProd_ofSepProd b hb] at this
  · exact Finset.prod_nonneg fun _ _ => Q1RW_nonneg d M hΔ _ _
  · exact Finset.prod_nonneg fun _ _ => Q1RW_nonneg d M hΔ _ _

private lemma Pprod_rem_bd {d r M : ℕ} {C₁ β : ℝ} (hC₁_pos : 0 < C₁) (hβ0 : 0 < β)
    (h24a1 : ∀ (x y : SM d 1 M) (t : ℝ), 0 ≤ t →
      Pkill d 1 M t x y ≤ C₁ * (1 + t) ^ (-(((1 * d : ℕ) : ℝ) / 2)))
    {K₀ : ℕ} (hK₀_pos : 0 < (K₀ : ℝ)) (hβ_le_K₀ : β ≤ (K₀ : ℝ))
    {j : ℕ} (hj : j ∈ Finset.range K₀) (w b : SProd d r M) :
    let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
    let C_Q1M : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 M) (SM d 1 M) ℝ)‖ + N_1 * ‖Lkill d 1 M‖ +
      ‖Lkill d 1 M‖ ^ 2 * Real.exp ‖Lkill d 1 M‖
    let D : ℝ := ((r * d : ℕ) : ℝ)
    let C₁_r : ℝ := (C₁ * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ r
    (Qprod d r M (β / (2 * (K₀ : ℝ))) ^ (2 * K₀ - 1 - j)) w b ≤
      C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) := by
  intro N_1 C_Q1M D C₁_r
  let C₁' : ℝ := C₁ * (2 : ℝ) ^ ((d : ℝ) / 2)
  let Δ : ℝ := β / (2 * (K₀ : ℝ))
  have hΔ0 : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hQ1M_nn, hQ1M_norm, hQ1M_err⟩ := discrete_step_pow_error (L := Lkill d 1 M)
    (fun _ _ => Lkill_off_nonneg d 1 M) (Lkill_row_sum_nonpos d 1 M) (N := N_1)
    (Nat.cast_nonneg _) (fun x => by rw [Lkill_one_diag d M x, neg_neg])
  have hC_Q1M_nn : 0 ≤ C_Q1M := by positivity
  have hP1_01 : ∀ (t : ℝ), 0 ≤ t → ∀ a c : SM d 1 M, 0 ≤ Pkill d 1 M t a c ∧ Pkill d 1 M t a c ≤ 1 := fun t ht a c =>
    ⟨matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d 1 M) ht a c,
      (Finset.single_le_sum (f := fun z => Pkill d 1 M t a z)
        (fun z _ => matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d 1 M) ht a z) (Finset.mem_univ c)).trans
        (matSemigroup_row_sum_le_one (fun _ _ => Lkill_off_nonneg d 1 M) (Lkill_row_sum_nonpos d 1 M) ht a)⟩
  have hQ1_01 : ∀ (m : ℕ) (a c : SM d 1 M), 0 ≤ (Q1RW d M Δ ^ m) a c ∧ (Q1RW d M Δ ^ m) a c ≤ 1 := fun m a c => by
    have hnn : ∀ z, 0 ≤ (Q1RW d M Δ ^ m) a z := fun z => mat_pow_nonneg (Q1RW_nonneg d M hΔ0.le) m a z
    have hrow : ∑ z : SM d 1 M, (Q1RW d M Δ ^ m) a z ≤ 1 :=
      mat_pow_row_sum_le_one (hQ1M_nn Δ hΔ0.le) (hQ1M_norm Δ hΔ0.le) m a
    exact ⟨hnn c, (Finset.single_le_sum (f := fun z => (Q1RW d M Δ ^ m) a z) (fun z _ => hnn z) (Finset.mem_univ c)).trans hrow⟩
  have hj' : j < K₀ := Finset.mem_range.mp hj
  let m : ℕ := 2 * K₀ - 1 - j
  have hm1 : 1 ≤ m := by omega
  have hm_ge : K₀ ≤ m := by omega
  let t_rem : ℝ := (m : ℝ) * Δ
  have ht_ge : β / 2 ≤ t_rem := by
    dsimp only [t_rem, Δ]
    calc β / 2 = (K₀ : ℝ) * (β / (2 * (K₀ : ℝ))) := by field_simp [hK₀_pos.ne']
      _ ≤ (m : ℝ) * (β / (2 * (K₀ : ℝ))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) hΔ0.le
  have ht_le_β : t_rem ≤ β := by
    dsimp only [t_rem, Δ]
    calc (m : ℝ) * (β / (2 * (K₀ : ℝ))) ≤ (2 * (K₀ : ℝ)) * (β / (2 * (K₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 * K₀ by omega)) hΔ0.le
      _ = β := by field_simp [hK₀_pos.ne']
  have ht_le_m : t_rem ≤ (m : ℝ) := by
    have h1 : t_rem ≤ (m : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg _)
    linarith
  have hΔ_m : t_rem / (m : ℝ) = Δ := by
    dsimp only [t_rem]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne']
  rw [Qprod_pow]
  have hdiff_m : |(∏ u : Fin r, (Q1RW d M Δ ^ m) (w u) (b u)) -
      (∏ u : Fin r, Pkill d 1 M t_rem (w u) (b u))| ≤ (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) := by
    have h1 := abs_prod_sub_prod_le (Finset.univ : Finset (Fin r))
      (fun u _ => (hQ1_01 m (w u) (b u)).1) (fun u _ => (hQ1_01 m (w u) (b u)).2)
      (fun u _ => (hP1_01 t_rem (by positivity) (w u) (b u)).1) (fun u _ => (hP1_01 t_rem (by positivity) (w u) (b u)).2)
    refine h1.trans ?_
    have hterm : ∀ u : Fin r, |(Q1RW d M Δ ^ m) (w u) (b u) -
        Pkill d 1 M t_rem (w u) (b u)| ≤ C_Q1M * β ^ 2 / (K₀ : ℝ) := fun u => by
      have ha := Matrix.norm_apply_le_linfty_opNorm (Q1RW d M Δ ^ m - Pkill d 1 M t_rem) (w u) (b u)
      rw [Matrix.sub_apply, Real.norm_eq_abs] at ha
      have hb := hQ1M_err m hm1 t_rem (by positivity) ht_le_m
      rw [hΔ_m] at hb
      have hnum : C_Q1M * t_rem ^ 2 ≤ C_Q1M * β ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_le_β) hC_Q1M_nn
      exact ha.trans (hb.trans ((div_le_div_of_nonneg_right hnum (Nat.cast_pos.mpr (by omega : 0 < m)).le).trans
        (div_le_div_of_nonneg_left (by positivity) hK₀_pos (by exact_mod_cast hm_ge))))
    calc ∑ u : Fin r, _ ≤ ∑ _u : Fin r, C_Q1M * β ^ 2 / (K₀ : ℝ) := Finset.sum_le_sum fun u _ => hterm u
      _ = (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hP1_bd : ∀ u : Fin r, Pkill d 1 M t_rem (w u) (b u) ≤ C₁' * β ^ (-((d : ℝ) / 2)) := fun u => by
    have h1 : Pkill d 1 M t_rem (w u) (b u) ≤ C₁ * (1 + t_rem) ^ (-((d : ℝ) / 2)) := by
      simpa using h24a1 (w u) (b u) t_rem (by positivity)
    have h2 : (1 + t_rem) ^ (-((d : ℝ) / 2)) ≤ (β / 2) ^ (-((d : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
    have h3 : (β / 2) ^ (-((d : ℝ) / 2)) = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) := by
      rw [Real.div_rpow hβ0.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    calc Pkill d 1 M t_rem (w u) (b u) ≤ C₁ * (1 + t_rem) ^ (-((d : ℝ) / 2)) := h1
      _ ≤ C₁ * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) hC₁_pos.le
      _ = C₁' * β ^ (-((d : ℝ) / 2)) := by dsimp only [C₁']; ring
  have hPprod_bd : (∏ u : Fin r, Pkill d 1 M t_rem (w u) (b u)) ≤ C₁_r * β ^ (-(D / 2)) := by
    calc ∏ u : Fin r, Pkill d 1 M t_rem (w u) (b u)
        ≤ ∏ _u : Fin r, (C₁' * β ^ (-((d : ℝ) / 2))) :=
          prod_le_prod_nonneg (fun u _ => (hP1_01 t_rem (by positivity) _ _).1) (fun u _ => hP1_bd u)
      _ = (C₁' * β ^ (-((d : ℝ) / 2))) ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = C₁_r * (β ^ (-((d : ℝ) / 2))) ^ r := by rw [mul_pow]
      _ = C₁_r * β ^ (-(D / 2)) := by
          rw [← Real.rpow_natCast (β ^ (-((d : ℝ) / 2))) r, ← Real.rpow_mul hβ0.le]
          congr 2; dsimp only [D]; push_cast; ring
  linarith [(abs_le.mp hdiff_m).2]

private lemma Qprod_exit_split {d r M : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (z : Ssep d r M) :
    (∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) ≤
      (if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
       then ((2 * r * d : ℕ) : ℝ) * Δ else 0) + (((2 * r * d : ℕ) : ℝ) * Δ) ^ 2 := by
  have hrow := Qprod_sub_QsepExtRW_row_sum_le hΔ z
  dsimp only at hrow
  by_cases h : ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
  · simp only [h, ↓reduceIte] at hrow ⊢
    nlinarith [sq_nonneg (((2 * r * d : ℕ) : ℝ) * Δ)]
  · simp only [h, ↓reduceIte, zero_add] at hrow ⊢
    exact hrow

private lemma Pprod_half_sum_le {d r M : ℕ} (hd : 3 ≤ d) {C₁ CG : ℝ} (hC₁_pos : 0 < C₁) (hCG_pos : 0 < CG)
    (h24a1 : ∀ (x y : SM d 1 M) (t : ℝ), 0 ≤ t →
      Pkill d 1 M t x y ≤ C₁ * (1 + t) ^ (-(((1 * d : ℕ) : ℝ) / 2)))
    (hGreen : ∀ (M : ℕ) (x y : SM d 1 M) (R : ℕ), 4 ≤ R →
      R ≤ linfDistXr (toXr x) (toXr y) → ∀ (K : ℕ) (Δ : ℝ), 0 < Δ → Δ ≤ 1 / 2 →
      Δ * ∑ k ∈ Finset.range K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ CG * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)))
    {R : ℕ} (hR8 : 8 ≤ R) {a b : Ssep d r M}
    (haR : ∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep a).1 u) ((toXrSep a).1 v))
    {β : ℝ} (hβ : 1 ≤ β) {K₀ : ℕ} (hK₀_npos : 0 < K₀) (hβ_le_K₀ : β ≤ (K₀ : ℝ)) :
    let D : ℝ := ((r * d : ℕ) : ℝ)
    let C₁_r : ℝ := (C₁ * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ r
    let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
    let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
    let C_Q1M : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 M) (SM d 1 M) ℝ)‖ + N_1 * ‖Lkill d 1 M‖ +
      ‖Lkill d 1 M‖ ^ 2 * Real.exp ‖Lkill d 1 M‖
    let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ + N_1 * ‖Lkill d 1 (M + 2)‖ +
      ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
    let cardδ : ℝ := ((5 ^ d : ℕ) : ℝ)
    let Δ : ℝ := β / (2 * (K₀ : ℝ))
    (∑ j ∈ Finset.range K₀, (QsepExtRW d r M Δ ^ j * (Qprod d r M Δ - QsepExtRW d r M Δ) *
      Qprod d r M Δ ^ (2 * K₀ - 1 - j)) (toProd a.1) (toProd b.1)) ≤
      C₁_r * N_rw * ((r * r : ℕ) : ℝ) * cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
        β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      (((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) +
        (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 +
        C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by
  intro D C₁_r N_rw N_1 C_Q1M C_Q1 cardδ Δ
  have hβ0 : 0 < β := by linarith
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_npos
  have hK₀_ge1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_npos
  have hΔ0 : 0 < Δ := by positivity
  have hK₀Δ : (K₀ : ℝ) * Δ = β / 2 := by dsimp only [Δ]; field_simp [hK₀_pos.ne']
  obtain ⟨hQsr_nn, hQsr_norm, _⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_rw)
    (Nat.cast_nonneg _) (Lsep_diag_ge_rw d r M)
  have hrow_Qsr : ∀ j : ℕ, ∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z ≤ 1 := fun j =>
    mat_pow_row_sum_le_one (hQsr_nn Δ hΔ0.le) (hQsr_norm Δ hΔ0.le) j a
  have hsplit_j : ∀ j ∈ Finset.range K₀,
      (QsepExtRW d r M Δ ^ j * (Qprod d r M Δ - QsepExtRW d r M Δ) *
        Qprod d r M Δ ^ (2 * K₀ - 1 - j)) (toProd a.1) (toProd b.1) ≤
      ((r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ) +
      (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * Δ) ^ 2 +
      C₁_r * β ^ (-(D / 2)) * (N_rw * Δ) *
        ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepRW d r M Δ ^ j) a z := by
    intro j hj
    have hterm1 : (QsepExtRW d r M Δ ^ j * (Qprod d r M Δ - QsepExtRW d r M Δ) *
        Qprod d r M Δ ^ (2 * K₀ - 1 - j)) (toProd a.1) (toProd b.1) ≤
        (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) *
          ∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z *
            ∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      have hflt : (∑ w : SProd d r M, ∑ z : SProd d r M,
          (QsepExtRW d r M Δ ^ j) (toProd a.1) z * (Qprod d r M Δ - QsepExtRW d r M Δ) z w *
            (Qprod d r M Δ ^ (2 * K₀ - 1 - j)) w (toProd b.1)) =
          ∑ z : Ssep d r M, ∑ w : SProd d r M,
            (QsepRW d r M Δ ^ j) a z * (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w *
              (Qprod d r M Δ ^ (2 * K₀ - 1 - j)) w (toProd b.1) := by
        rw [Finset.sum_comm]
        have hsub : (∑ z : SProd d r M, ∑ w : SProd d r M,
            (QsepExtRW d r M Δ ^ j) (toProd a.1) z * (Qprod d r M Δ - QsepExtRW d r M Δ) z w *
              (Qprod d r M Δ ^ (2 * K₀ - 1 - j)) w (toProd b.1)) =
            ∑ z ∈ Finset.univ.filter (fun z : SProd d r M => isSepProd z),
              ∑ w : SProd d r M, (QsepExtRW d r M Δ ^ j) (toProd a.1) z *
                (Qprod d r M Δ - QsepExtRW d r M Δ) z w *
                (Qprod d r M Δ ^ (2 * K₀ - 1 - j)) w (toProd b.1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with hz
          · rfl
          · exact Finset.sum_eq_zero fun w _ => by
              simp only [QsepExtRW_pow, hz, ↓reduceDIte, zero_mul]
        rw [hsub]
        refine Finset.sum_bij (fun z hz => ofSepProd z (Finset.mem_filter.mp hz).2)
          (fun _ _ => Finset.mem_univ _)
          (fun u hu v hv h' => by
            rw [← toProd_ofSepProd u (Finset.mem_filter.mp hu).2,
              ← toProd_ofSepProd v (Finset.mem_filter.mp hv).2, h'])
          (fun s _ => ⟨toProd s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, ofSepProd_toProd s s.2⟩)
          (fun z hz => Finset.sum_congr rfl fun w _ => by
            have hz' := (Finset.mem_filter.mp hz).2
            simp only [QsepExtRW_pow, hz', ↓reduceDIte, toProd_ofSepProd z hz'])
      rw [hflt]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
      have h1 : 0 ≤ (QsepRW d r M Δ ^ j) a z := mat_pow_nonneg (hQsr_nn Δ hΔ0.le) j a z
      have h2 : 0 ≤ (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w :=
        sub_nonneg.mpr (QsepExtRW_le_Qprod d r M hΔ0.le _ _)
      have hrem := Pprod_rem_bd hC₁_pos hβ0 h24a1 hK₀_pos hβ_le_K₀ hj w (toProd b.1)
      calc (QsepRW d r M Δ ^ j) a z * (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w *
            (Qprod d r M Δ ^ (2 * K₀ - 1 - j)) w (toProd b.1)
          ≤ (QsepRW d r M Δ ^ j) a z * (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w *
            (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem (mul_nonneg h1 h2)
        _ = (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) *
            ((QsepRW d r M Δ ^ j) a z * (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) := by ring
    have htot_le : (∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z *
          ∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) ≤
        N_rw * Δ + (N_rw * Δ) ^ 2 := by
      calc _ ≤ ∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z * (N_rw * Δ + (N_rw * Δ) ^ 2) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              ((Qprod_exit_split hΔ0.le z).trans (by
                split_ifs <;> nlinarith [mul_nonneg (Nat.cast_nonneg (2 * r * d)) hΔ0.le]))
              (mat_pow_nonneg (hQsr_nn Δ hΔ0.le) j a z)
        _ = (∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z) * (N_rw * Δ + (N_rw * Δ) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (N_rw * Δ + (N_rw * Δ) ^ 2) := mul_le_mul_of_nonneg_right (hrow_Qsr j) (by positivity)
        _ = N_rw * Δ + (N_rw * Δ) ^ 2 := one_mul _
    have hterm2 : (∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z *
          ∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) ≤
        (N_rw * Δ) ^ 2 + (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
            (QsepRW d r M Δ ^ j) a z := by
      calc _ ≤ ∑ z : Ssep d r M, ((QsepRW d r M Δ ^ j) a z * (N_rw * Δ) ^ 2 +
            (QsepRW d r M Δ ^ j) a z *
              (if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
               then N_rw * Δ else 0)) :=
          Finset.sum_le_sum fun z _ => by
            have hnn : 0 ≤ (QsepRW d r M Δ ^ j) a z := mat_pow_nonneg (hQsr_nn Δ hΔ0.le) j a z
            have := mul_le_mul_of_nonneg_left (Qprod_exit_split hΔ0.le z) hnn
            linarith
        _ = (∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z) * (N_rw * Δ) ^ 2 +
            ∑ z : Ssep d r M, (QsepRW d r M Δ ^ j) a z *
              (if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
               then N_rw * Δ else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ 1 * (N_rw * Δ) ^ 2 + ∑ z : Ssep d r M, (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
              if l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2 then (QsepRW d r M Δ ^ j) a z else 0 := by
          refine add_le_add (mul_le_mul_of_nonneg_right (hrow_Qsr j) (sq_nonneg _))
            (Finset.sum_le_sum fun z _ => ?_)
          have hz_nn : 0 ≤ (QsepRW d r M Δ ^ j) a z := mat_pow_nonneg (hQsr_nn Δ hΔ0.le) j a z
          split_ifs with hex
          · obtain ⟨u₀, v₀, huv, h2⟩ := hex
            rw [mul_comm ((QsepRW d r M Δ ^ j) a z)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin r =>
              ∑ v ∈ Finset.univ.erase u, if l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) = 2 then (QsepRW d r M Δ ^ j) a z else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ u₀))
            refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin r =>
              if l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v) = 2 then (QsepRW d r M Δ ^ j) a z else 0)
              (fun _ _ => by split_ifs <;> linarith) (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v₀⟩))
            simp [h2]
          · rw [mul_zero]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        _ = (N_rw * Δ) ^ 2 + (N_rw * Δ) * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepRW d r M Δ ^ j) a z := by
          rw [one_mul, ← Finset.mul_sum]; congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₀ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v₀ _ => (Finset.sum_filter _ _).symm
    have hdiv1 : (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) ≤ (r : ℝ) * C_Q1M * β ^ 2 :=
      div_le_self (by positivity) hK₀_ge1
    have h1 := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ C₁_r * β ^ (-(D / 2)))
    have h2 := mul_le_mul_of_nonneg_left htot_le (by positivity : 0 ≤ (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ))
    have h3 := mul_le_mul_of_nonneg_right hdiv1 (sq_nonneg (N_rw * Δ))
    linarith
  have hsum_all := Finset.sum_le_sum hsplit_j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum_all
  have hfirst_le : (K₀ : ℝ) * (((r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ)) ≤
      ((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) / (K₀ : ℝ) := by
    have heq : (K₀ : ℝ) * (((r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ)) * (N_rw * Δ)) =
        ((K₀ : ℝ) * Δ) * (((r : ℝ) * C_Q1M * β ^ 2) * N_rw / (K₀ : ℝ)) := by ring
    rw [heq, hK₀Δ]
    have hnn : 0 ≤ ((r : ℝ) * C_Q1M * β ^ 2) * N_rw / (K₀ : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : β / 2 ≤ β) hnn
    linarith [show β * (((r : ℝ) * C_Q1M * β ^ 2) * N_rw / (K₀ : ℝ)) =
      ((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) / (K₀ : ℝ) by ring]
  have hquad_le : (K₀ : ℝ) * ((C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * Δ) ^ 2) ≤
      (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 / (K₀ : ℝ) := by
    have hsq : (K₀ : ℝ) * (N_rw * Δ) ^ 2 ≤ (N_rw * β) ^ 2 / (K₀ : ℝ) := by
      dsimp only [Δ]
      have : (K₀ : ℝ) * (N_rw * (β / (2 * (K₀ : ℝ)))) ^ 2 = (N_rw * β) ^ 2 / (4 * (K₀ : ℝ)) := by
        field_simp [hK₀_pos.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hK₀_pos (by linarith)
    calc _ = (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * ((K₀ : ℝ) * (N_rw * Δ) ^ 2) := by ring
      _ ≤ (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * ((N_rw * β) ^ 2 / (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hswap_sum : (∑ j ∈ Finset.range K₀, C₁_r * β ^ (-(D / 2)) * (N_rw * Δ) *
      ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepRW d r M Δ ^ j) a z) =
      C₁_r * β ^ (-(D / 2)) * N_rw *
        ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
          (Δ * ∑ j ∈ Finset.range K₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepRW d r M Δ ^ j) a z) := by
    have h1 : ∀ j ∈ Finset.range K₀,
        C₁_r * β ^ (-(D / 2)) * (N_rw * Δ) *
          ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepRW d r M Δ ^ j) a z =
        (C₁_r * β ^ (-(D / 2)) * N_rw) *
          (Δ * ∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
            ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
              (QsepRW d r M Δ ^ j) a z) := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u₀ _ => Finset.sum_comm
  have hpairs_le : (∑ u₀ : Fin r, ∑ v₀ ∈ Finset.univ.erase u₀,
      (Δ * ∑ j ∈ Finset.range K₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepRW d r M Δ ^ j) a z)) ≤
      ((r * r : ℕ) : ℝ) * (cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
        β * cardδ * C_Q1 * β ^ 2 / (K₀ : ℝ)) := by
    let Bpair : ℝ := cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      β * cardδ * C_Q1 * β ^ 2 / (K₀ : ℝ)
    have hB_nn : 0 ≤ Bpair := by positivity
    calc _ ≤ ∑ u₀ : Fin r, ∑ _v₀ ∈ Finset.univ.erase u₀, Bpair :=
          Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun v₀ hv₀ =>
            QsepRW_pair_green_sum_le hd hCG_pos hGreen hR8 haR
              (Ne.symm (Finset.mem_erase.mp hv₀).1) hβ hK₀_npos hβ_le_K₀
      _ = (∑ u₀ : Fin r, ((Finset.univ.erase u₀).card : ℝ)) * Bpair := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ ((r * r : ℕ) : ℝ) * Bpair := by
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          have hle : ∑ u₀ : Fin r, (Finset.univ.erase u₀).card ≤ r * r := by
            calc ∑ u₀ : Fin r, (Finset.univ.erase u₀).card
                ≤ ∑ _u₀ : Fin r, (Finset.univ : Finset (Fin r)).card :=
                  Finset.sum_le_sum fun u₀ _ => Finset.card_le_card (Finset.erase_subset _ _)
              _ = r * r := by simp
          exact_mod_cast hle
  have hthird_le := mul_le_mul_of_nonneg_left hpairs_le (by positivity : 0 ≤ C₁_r * β ^ (-(D / 2)) * N_rw)
  rw [hswap_sum] at hsum_all
  have halg : C₁_r * β ^ (-(D / 2)) * N_rw *
      (((r * r : ℕ) : ℝ) * (cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
        β * cardδ * C_Q1 * β ^ 2 / (K₀ : ℝ))) =
      C₁_r * N_rw * ((r * r : ℕ) : ℝ) * cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
        β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      (C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by
    ring
  have hadd_div : ((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) / (K₀ : ℝ) +
      (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 / (K₀ : ℝ) +
      (C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) =
      (((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) +
        (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 +
        C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ) := by ring
  linarith

/-- **Continuous-time independent-RW collision bound (`Pprod - Psep`)**:
for `d ≥ 3, r ≥ 2`, `β ≥ 1`, and `R ≥ 8` with `x, y` both `R`-separated in `ℓ^∞`,
`(∏ u, Pkill d 1 M β (toProd x.1 u) (toProd y.1 u)) - Psep d r M β x y ≤ C * β^(-(r*d)/2) * R^(2 - d)`
(uniformly in box size `M`). -/
theorem Pprod_sub_Psep_le (d r : ℕ) (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x y : Ssep d r M) (R : ℕ), 8 ≤ R →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep x).1 u) ((toXrSep x).1 v)) →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep y).1 u) ((toXrSep y).1 v)) →
      ∀ β : ℝ, 1 ≤ β →
        (∏ u : Fin r, Pkill d 1 M β (toProd x.1 u) (toProd y.1 u)) - Psep d r M β x y ≤
          C * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, h24a1⟩ := Pkill_on_diag_bound d 1 hd (by omega)
  obtain ⟨CG, hCG_pos, hGreen⟩ := Pkill_one_green_sum_bound d hd
  let D : ℝ := ((r * d : ℕ) : ℝ)
  let C₁_r : ℝ := (C₁ * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ r
  let C : ℝ := 2 * C₁_r * ((2 * r * d : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) * ((5 ^ d : ℕ) : ℝ) *
    CG * (3 : ℝ) ^ ((d : ℝ) - 2)
  have hC_pos : 0 < C := by
    have h2rd : (0 : ℝ) < ((2 * r * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hrr : (0 : ℝ) < ((r * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have h5d : (0 : ℝ) < ((5 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    positivity
  refine ⟨C, hC_pos, fun M x y R hR8 hxR hyR β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
  obtain ⟨hQ1M_nn, hQ1M_norm, hQ1M_err⟩ := discrete_step_pow_error (L := Lkill d 1 M)
    (fun _ _ => Lkill_off_nonneg d 1 M) (Lkill_row_sum_nonpos d 1 M) (N := N_1)
    (Nat.cast_nonneg _) (fun x => by rw [Lkill_one_diag d M x, neg_neg])
  obtain ⟨_, _, hQsr_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_rw)
    (Nat.cast_nonneg _) (Lsep_diag_ge_rw d r M)
  let C_Q1M : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 M) (SM d 1 M) ℝ)‖ + N_1 * ‖Lkill d 1 M‖ +
    ‖Lkill d 1 M‖ ^ 2 * Real.exp ‖Lkill d 1 M‖
  let C_Qsr : ℝ := N_rw ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_rw * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ + N_1 * ‖Lkill d 1 (M + 2)‖ +
    ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
  let cardδ : ℝ := ((5 ^ d : ℕ) : ℝ)
  let Cerr : ℝ := ((r : ℝ) * C_Q1M + C_Qsr) * β ^ 2 +
    2 * (((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) +
      (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 +
      C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2)
  refine le_of_le_add_div_eventually (Kmin := Nat.ceil β + 1) (C := Cerr) fun K₀ hK₀ => ?_
  have hK₀_npos : 0 < K₀ := by omega
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_npos
  have hβ_le_K₀ : β ≤ (K₀ : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ K₀ by omega))
  let Δ : ℝ := β / (2 * (K₀ : ℝ))
  have hΔ0 : 0 < Δ := by positivity
  have h2K₀_ge : 1 ≤ 2 * K₀ := by omega
  have hβ_le_2K₀ : β ≤ ((2 * K₀ : ℕ) : ℝ) := by push_cast; linarith
  have hΔ_eq : β / ((2 * K₀ : ℕ) : ℝ) = Δ := by dsimp only [Δ]; push_cast; rfl
  have hP1_01 : ∀ a b : SM d 1 M, 0 ≤ Pkill d 1 M β a b ∧ Pkill d 1 M β a b ≤ 1 := fun a b =>
    ⟨matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d 1 M) hβ0.le a b,
      (Finset.single_le_sum (f := fun z => Pkill d 1 M β a z)
        (fun z _ => matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d 1 M) hβ0.le a z) (Finset.mem_univ b)).trans
        (matSemigroup_row_sum_le_one (fun _ _ => Lkill_off_nonneg d 1 M) (Lkill_row_sum_nonpos d 1 M) hβ0.le a)⟩
  have hQ1_01 : ∀ a b : SM d 1 M, 0 ≤ (Q1RW d M Δ ^ (2 * K₀)) a b ∧ (Q1RW d M Δ ^ (2 * K₀)) a b ≤ 1 := fun a b => by
    have hnn : ∀ c, 0 ≤ (Q1RW d M Δ ^ (2 * K₀)) a c := fun c => mat_pow_nonneg (Q1RW_nonneg d M hΔ0.le) (2 * K₀) a c
    have hrow : ∑ c : SM d 1 M, (Q1RW d M Δ ^ (2 * K₀)) a c ≤ 1 :=
      mat_pow_row_sum_le_one (hQ1M_nn Δ hΔ0.le) (hQ1M_norm Δ hΔ0.le) (2 * K₀) a
    exact ⟨hnn b, (Finset.single_le_sum (f := fun c => (Q1RW d M Δ ^ (2 * K₀)) a c) (fun c _ => hnn c) (Finset.mem_univ b)).trans hrow⟩
  have hdiff_Qprod : |(∏ u : Fin r, Pkill d 1 M β (toProd x.1 u) (toProd y.1 u)) -
      (Qprod d r M Δ ^ (2 * K₀)) (toProd x.1) (toProd y.1)| ≤ (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) := by
    rw [Qprod_pow]
    have h1 := abs_prod_sub_prod_le (Finset.univ : Finset (Fin r))
      (fun u _ => (hP1_01 (toProd x.1 u) (toProd y.1 u)).1) (fun u _ => (hP1_01 (toProd x.1 u) (toProd y.1 u)).2)
      (fun u _ => (hQ1_01 (toProd x.1 u) (toProd y.1 u)).1) (fun u _ => (hQ1_01 (toProd x.1 u) (toProd y.1 u)).2)
    refine h1.trans ?_
    have hterm : ∀ u : Fin r, |Pkill d 1 M β (toProd x.1 u) (toProd y.1 u) -
        (Q1RW d M Δ ^ (2 * K₀)) (toProd x.1 u) (toProd y.1 u)| ≤ C_Q1M * β ^ 2 / (K₀ : ℝ) := fun u => by
      have ha := Matrix.norm_apply_le_linfty_opNorm (Q1RW d M Δ ^ (2 * K₀) - Pkill d 1 M β) (toProd x.1 u) (toProd y.1 u)
      rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_comm] at ha
      have hb := hQ1M_err (2 * K₀) h2K₀_ge β hβ0.le hβ_le_2K₀
      rw [hΔ_eq] at hb
      refine ha.trans (hb.trans ?_)
      push_cast; exact div_le_div_of_nonneg_left (by positivity) hK₀_pos (by linarith)
    calc ∑ u : Fin r, _ ≤ ∑ _u : Fin r, C_Q1M * β ^ 2 / (K₀ : ℝ) := Finset.sum_le_sum fun u _ => hterm u
      _ = (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiff_Qsr : |Psep d r M β x y - (QsepRW d r M Δ ^ (2 * K₀)) x y| ≤ C_Qsr * β ^ 2 / (K₀ : ℝ) := by
    have h1 := Matrix.norm_apply_le_linfty_opNorm (QsepRW d r M Δ ^ (2 * K₀) - Psep d r M β) x y
    rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := hQsr_err (2 * K₀) h2K₀_ge β hβ0.le hβ_le_2K₀
    rw [hΔ_eq] at h2
    refine h1.trans (h2.trans ?_)
    push_cast; exact div_le_div_of_nonneg_left (by positivity) hK₀_pos (by linarith)
  have hQprod_symm : ∀ a b : SProd d r M, Qprod d r M Δ a b = Qprod d r M Δ b a := fun a b => by
    unfold Qprod; exact Finset.prod_congr rfl fun u _ => Q1RW_symm d M Δ (a u) (b u)
  have hQsepE_symm : ∀ a b : SProd d r M, QsepExtRW d r M Δ a b = QsepExtRW d r M Δ b a := fun a b => by
    unfold QsepExtRW
    by_cases ha : isSepProd a <;> by_cases hb : isSepProd b <;> simp [ha, hb]
    unfold QsepRW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm (a := ofSepProd a ha), Lsep_symm d r M]
  have hhalf := mat_pow_two_mul_sub_le hQprod_symm hQsepE_symm
    (QsepExtRW_nonneg d r M hΔ0.le) (QsepExtRW_le_Qprod d r M hΔ0.le) K₀ (toProd x.1) (toProd y.1)
  have hy_sep : isSepProd (toProd y.1) := y.2
  rw [Matrix.sub_apply, QsepExtRW_pow] at hhalf
  simp only [hy_sep, ↓reduceDIte, ofSepProd_toProd] at hhalf
  have hFx := Pprod_half_sum_le hd hC₁_pos hCG_pos (h24a1 M) hGreen hR8 (b := y) hxR hβ hK₀_npos hβ_le_K₀
  have hFy := Pprod_half_sum_le hd hC₁_pos hCG_pos (h24a1 M) hGreen hR8 (b := x) hyR hβ hK₀_npos hβ_le_K₀
  have hdQp := (abs_le.mp hdiff_Qprod).2
  have hdQsr := (abs_le.mp hdiff_Qsr).1
  have hC_eq : 2 * (C₁_r * N_rw * ((r * r : ℕ) : ℝ) * cardδ * CG * (3 : ℝ) ^ ((d : ℝ) - 2) *
      β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ))) =
      C * β ^ (-(D / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by dsimp only [C, N_rw, cardδ]; ring
  have hCerr_eq : (r : ℝ) * C_Q1M * β ^ 2 / (K₀ : ℝ) + C_Qsr * β ^ 2 / (K₀ : ℝ) +
      2 * ((((r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) +
        (C₁_r * β ^ (-(D / 2)) + (r : ℝ) * C_Q1M * β ^ 2) * (N_rw * β) ^ 2 +
        C₁_r * β ^ (-(D / 2)) * (N_rw * β) * ((r * r : ℕ) : ℝ) * cardδ * C_Q1 * β ^ 2) / (K₀ : ℝ)) =
      Cerr / (K₀ : ℝ) := by dsimp only [Cerr]; ring
  linarith

end
end TothPTL
