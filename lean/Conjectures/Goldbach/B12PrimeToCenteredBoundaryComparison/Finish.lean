import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Correlation

noncomputable section
namespace B12P.Core
open Finset Filter

def Progress (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n B q X : ℕ, 4 ≤ n → B ≤ n →
    0 < q → q ≤ n → X ≤ n →
    |AP n q X (V n (U n) B)| ≤ C * T n ^ 40 * apCost n B q

def cost (K C A₀ : ℝ) := 42 * (14 * K) + 42 * C + (errConst A₀ + 9)

lemma rv {K C : ℝ} (hK : Harm K) (hv : Progress C) {n B B' : ℕ}
    (hg : Green n) (hp : Pair n B B') (A₀ : ℝ) :
    small n (corr n (R n B) (V n (U n) B')) (cost K C A₀) := by
  have hf : APbound n B' (V n (U n) B') C :=
    ⟨hv.1,fun q X hq hqn hX => hv.2 n B' q X hg.1
      (hp.2.2.2.1.trans (B₂_n hg.one)) hq hqn hX⟩
  refine (corr_R hf hg hp).mono ?_
  unfold cost
  linarith only [hK.1,errConst_nn A₀]

lemma rr {K C : ℝ} (hK : Harm K) (hv : Progress C) {n B B' : ℕ}
    (hg : Green n) (hp : Pair n B B') (A₀ : ℝ) :
    small n (corr n (R n B) (R n B')) (cost K C A₀) := by
  have hf : APbound n B' (R n B') (14 * K) :=
    ⟨by linarith only [hK.1],fun q X hq hqn hX => R_AP hK hg.one hq hqn hX
      (hp.2.2.2.1.trans (B₂_n hg.one))⟩
  refine (corr_R hf hg hp).mono ?_
  unfold cost
  linarith only [hv.1,errConst_nn A₀]

lemma evr {A₀ K C : ℝ} (hK : Harm K) (hv : Progress C) (hw : WaveBound A₀)
    {n B : ℕ} {f : ℕ → ℝ} (hg : Green n) (hB : U n ≤ B) (hBn : B ≤ B₂ n)
    (hf : energy n f ≤ 9 * (n : ℝ) * J n ^ 20) :
    small n (corr n (err n B) f) (cost K C A₀) := by
  have hc := errConst_nn A₀
  have h : 9 * (n : ℝ) * J n ^ 20 ≤ (errConst A₀ + 9) * (n : ℝ) * J n ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hc) (by positivity)) (by positivity)
  refine (corr_err hw hg hB hBn (hf.trans h)).mono ?_
  unfold cost
  linarith only [hK.1,hv.1]

def delta (n B B' : ℕ) :=
  corr n (V n (U n) B) (V n (U n) B') - corr n (Q n B) (Q n B')

lemma expand (n B B' : ℕ) :
    delta n B B' =
    ((corr n (V n (U n) B) (R n B') + corr n (V n (U n) B) (err n B')) +
     (corr n (R n B) (V n (U n) B') + corr n (err n B) (V n (U n) B'))) -
    ((corr n (R n B) (R n B') + corr n (R n B) (err n B')) +
     (corr n (err n B) (R n B') + corr n (err n B) (err n B'))) := by
  simp only [delta,corr,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold err
  ring

lemma pair_delta {K C A₀ : ℝ} (hK : Harm K) (hv : Progress C) (hw : WaveBound A₀)
    {n B B' : ℕ} (hg : Green n) (hp : Pair n B B') :
    small n (delta n B B') (8 * cost K C A₀) := by
  have hee : small n (corr n (err n B) (err n B')) (cost K C A₀) := by
    refine (corr_err hw hg hp.1 hp.2.1 (energy_err' hw hg hp.symm.1 hp.symm.2.1)).mono ?_
    unfold cost
    linarith only [hK.1,hv.1]
  have hvr := rv hK hv hg hp.symm A₀
  have hve := evr hK hv hw hg hp.symm.1 hp.symm.2.1 (energy_V n B)
  have hre := evr hK hv hw hg hp.symm.1 hp.symm.2.1 (energy_R n B)
  rw [corr_symm] at hvr hve hre
  have hev := evr hK hv hw hg hp.1 hp.2.1 (energy_V n B')
  have her := evr hK hv hw hg hp.1 hp.2.1 (energy_R n B')
  rw [expand]
  have h := ((hvr.add hve).add ((rv hK hv hg hp A₀).add hev)).sub
    (((rr hK hv hg hp A₀).add hre).add (her.add hee))
  exact h.mono (le_of_eq (by ring))

def difference (n : ℕ) :=
  corr n (V n (U n) (B₁ n)) (V n (B₁ n) (B₂ n)) -
    corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)

lemma difference_eq {n : ℕ} (hn : 1 ≤ n) :
    difference n = delta n (B₁ n) (B₂ n) - delta n (B₁ n) (B₁ n) := by
  rw [difference,V_diff (U_B₁ hn) (B₁_B₂ hn)]
  simp only [delta,corr,mul_sub,sum_sub_distrib]
  ring

lemma final_bound {K C A₀ : ℝ} (hK : Harm K) (hv : Progress C) (hw : WaveBound A₀)
    {n : ℕ} (hg : Green n) : small n (difference n) (16 * cost K C A₀) := by
  have hl := U_B₁ hg.one
  have hu := B₁_B₂ hg.one
  have h12 : Pair n (B₁ n) (B₂ n) := ⟨hl,hu,hl.trans hu,le_rfl,.inl le_rfl⟩
  have h11 : Pair n (B₁ n) (B₁ n) := ⟨hl,hu,hl,hu,.inl le_rfl⟩
  rw [difference_eq hg.one]
  exact ((pair_delta hK hv hw hg h12).sub (pair_delta hK hv hw hg h11)).mono (le_of_eq (by ring))

theorem finish {K C A₀ : ℝ} (hK : Harm K) (hv : Progress C) (hw : WaveBound A₀) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖difference n‖ ≤ e * (n : ℝ) := by
  intro e he
  have hJ := tendsto_J.eventually (eventually_ge_atTop (16 * cost K C A₀ / e))
  apply eventually_atTop.1
  filter_upwards [eventually_green,hJ] with n hg h
  intro _
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ (J_pos n)
  refine le_trans (final_bound hK hv hw hg) ?_
  have hbound := (div_le_iff₀ he).mp h
  exact (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg n)).trans_eq (by ring)

end B12P.Core
