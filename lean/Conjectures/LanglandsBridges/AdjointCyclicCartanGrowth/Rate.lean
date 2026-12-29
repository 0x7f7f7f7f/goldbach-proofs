import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Adjoin
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.AdjoinGrowth
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PrimitiveMat
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.InverseSeries
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Perron

noncomputable section
open scoped Classical
namespace ACG

private theorem rate_of_bounds {s f : ℕ → ℕ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ n, PowerSeries.coeff n (hilbert s) = (f n : ℝ))
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ n, c * R ^ n ≤ (f n : ℝ))
    (hu : ∀ T : ℝ, R < T → ExpBound T f) : rate s = R := by
  obtain ⟨c, hc0, hlow⟩ := hl
  have conv : {t : ℝ | 0 ≤ t ∧ Summable (fun n => (f n : ℝ) * t ^ n)} = Set.Ico 0 R⁻¹ := by
    ext t
    constructor
    · rintro ⟨ht, hs⟩
      refine ⟨ht, lt_of_not_ge fun h => ?_⟩
      have hrt : 1 ≤ R * t := (inv_le_iff_one_le_mul₀' hR).mp h
      obtain ⟨n, hn⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hc0)).exists
      apply hn.not_ge
      calc
        c ≤ c * (R * t) ^ n := le_mul_of_one_le_right hc0.le (one_le_pow₀ hrt)
        _ = c * R ^ n * t ^ n := by rw [mul_pow, mul_assoc]
        _ ≤ (f n : ℝ) * t ^ n := mul_le_mul_of_nonneg_right (hlow n) (pow_nonneg ht n)
    · rintro ⟨ht, hlt⟩
      have hex : ∃ T : ℝ, R < T ∧ T * t < 1 := by
        rcases ht.eq_or_lt with hz | ht'
        · exact ⟨R + 1, by linarith, by simp [← hz]⟩
        · obtain ⟨T, hT, htT⟩ := exists_between ((lt_inv_comm₀ ht' hR).mp hlt)
          exact ⟨T, hT, lt_of_not_ge fun h => htT.not_ge ((inv_le_iff_one_le_mul₀ ht').mpr h)⟩
      obtain ⟨T, hT, hTt⟩ := hex
      obtain ⟨C, _, hC⟩ := hu T hT
      have hs := summable_geometric_of_lt_one (mul_nonneg (hR.trans hT).le ht) hTt
      refine ⟨ht, Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.mul_left C)⟩
      intro n
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg ht n)
  simp only [rate, hc, Nat.abs_cast, conv, csSup_Ico (inv_pos.mpr hR), inv_inv]

theorem rate_eq {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop} {S : Finset A}
    (hg : GrowthData N S) {R : ℝ} (hR : 0 < R) {u : ↥S → ℝ}
    (hu : ∀ i, 0 < u i) (he : (matN N S).mulVec u = R • u) : rate (numH N) = R := by
  obtain ⟨hub, c, hc, hl⟩ := core_growth hg hR hu he
  refine rate_of_bounds hR (hilbert_numN N) ?_ ?_
  · exact ⟨c, hc, fun n =>
      (hl n).trans (Nat.cast_le.mpr (numN_mono N (Finset.subset_univ S) n))⟩
  · intro T ht
    exact adjoin_growth hg.1 hg.2.2.1 (Finset.subset_univ S) (fun _ _ h => h) hR ht hub

theorem rate_positive_eigen {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop}
    {S : Finset A} (hg : GrowthData N S) :
    40 ≤ rate (numH N) ∧ ∃ u : ↥S → ℝ, (∀ i, 0 < u i) ∧
      (matN N S).mulVec u = rate (numH N) • u := by
  obtain ⟨R, hR, u, hu, he⟩ :=
    perron40 (matN N S) (mat_nonneg N S) (mat_primitive hg) hg.2.2.2.2.2.2.2
  rw [rate_eq hg (show 0 < R by linarith) hu he]
  exact ⟨hR, u, hu, he⟩

end ACG
