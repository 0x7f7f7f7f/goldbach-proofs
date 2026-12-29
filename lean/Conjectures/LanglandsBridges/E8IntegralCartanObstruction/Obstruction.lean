import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Jets
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.FirstArith
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.High
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Eliminate
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.XiCoeff

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [Field K] [CharP K 3]

private theorem pos_of_third {b : L} (hb : Rt b) (h : 0 < b 3) : 0 < ht b := by
  rcases lt_or_gt_of_ne (bruhatRoots.ht_ne b hb) with hn | hp
  · exact False.elim (h.not_ge (rt_neg_coord hb hn 3))
  · exact hp

private theorem third_weight (κ : I → ℕ) {b : L} (hb : Rt b) (h : 0 < b 3) :
    b 3 * (κ 3 : ℤ) ≤ wt κ b :=
  Finset.single_le_sum (f := fun i => b i * (κ i : ℤ))
    (fun i _ => mul_nonneg (rt_pos hb (pos_of_third hb h) i) (Int.natCast_nonneg _))
    (Finset.mem_univ (3 : I))

-- On the third node the two height-23 coordinates have grade two.
-- The linear part of the second jet cancels in their sum.
private theorem obstruction (κ : I → ℕ) (c d : K) (hc : c ≠ 0)
    (X Q Z W : Space K)
    (hz : Z = c • rv K beta + ad X (xi K))
    (hw : (2 : K) • W = (2*d) • rv K beta + ad Q (xi K) + ad X (c • rv K beta + Z))
    (h1 : cut κ 1 Z) (h2 : cut κ 2 W)
    (hp : coord X pivot = -c) (hk : 2 ≤ κ 3) : False := by
  have hZ (a : L) (ha : Rt a) (ht : 0 < a 3) : coord Z a = 0 := by
    apply h1 a ha
    have hh := third_weight κ ha ht
    have ht' : 1 ≤ a 3 := by omega
    have hk' : 2 ≤ (κ 3 : ℤ) := by omega
    nlinarith
  have hW (a : L) (ha : Rt a) (ht : a 3 = 2) : coord W a = 0 := by
    apply h2 a ha
    have hh := third_weight κ ha (by omega)
    rw [ht] at hh
    omega
  have hX : ∀ b ∈ twos, coord X b = 0 := by
    apply xi_twos_zero
    intro b hb ht hn
    have he := first_row c X Z hz b hb (pos_of_third hb ht)
    rw [hZ b hb ht, ite_eq_right hn, zero_add] at he
    exact he.symm
  have hh (a : L) (ha : Rt a) (ht : a 3 = 2) (hn : a ≠ beta) :
      coord (ad Q (xi K)) a + c * coord (ad X (rv K beta)) a = 0 := by
    have h := congrArg (fun v => coord v a) hw
    rw [map_add, map_smul, coord_smul, hW a ha ht, mul_zero, coord_add, coord_add,
      coord_smul, coord_rv K beta ha, ite_eq_right hn, mul_zero, zero_add, coord_add,
      high_zero X Z hX hZ a ha ht, add_zero, coord_smul] at h
    exact h.symm
  have ha := hh highA highA_rt rfl (by decide +kernel)
  have hb := hh highB highB_rt rfl (by decide +kernel)
  rw [ad_beta_A, mul_zero, add_zero, ad_xi_pos Q _ highA_rt highA_ht] at ha
  rw [ad_beta_B, hp, ad_xi_pos Q _ highB_rt highB_ht] at hb
  have hy := xi_cancel Q
  rw [ha, zero_add] at hy
  rw [hy, zero_add] at hb
  exact mul_ne_zero hc (neg_ne_zero.mpr hc) hb

theorem restrict (c : PowerSeries K) (κ : I → ℕ) (word : List (L × PowerSeries K))
    (hc : PowerSeries.order c = 1) (hw : ∀ p ∈ word, Rt p.1)
    (hv : ∀ b : L, Rt b →
      (PowerSeries.X : PowerSeries K) ^ (wt κ b).toNat ∣ (word.foldl step (0, source c)).2 b) :
    let h := 6 * κ 0 + 3 * κ 1 + 4 * κ 2 + 2 * κ 3 +
      5 * κ 4 + 4 * κ 5 + 3 * κ 6 + 2 * κ 7
    κ 3 ≤ 1 ∧ (κ 7 = 0 → 7 ≤ h →
      ∃ m : ℕ, 0 < m ∧
        κ = ![0,0,0,(if h % 3 = 2 then 1 else 0),0,
              (if h % 3 = 1 then 1 else 0),m,0]) := by
  intro h
  obtain ⟨a, d, ha, X, Q, Z, W, hz, hq, h1, h2⟩ := normalized c κ word hc hw hv
  obtain ⟨hp, hs⟩ := first_arith κ a ha X Z (first_row a X Z hz) h1
  have hk : κ 3 ≤ 1 := by
    by_contra! hh
    exact obstruction κ a d ha X Q Z W hz hq h1 h2 (hp hh) hh
  exact ⟨hk, hs hk⟩

end EIC
