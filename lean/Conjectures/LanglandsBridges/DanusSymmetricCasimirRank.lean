import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusSymmetricCasimirRank : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (e : I → ℚ) (u : I),
      Fintype.card I = 30876 → e u = -60 →
      (∑ i, e i) = 7440 → (∑ i, e i ^ 2) = 669600 →
      let S := Finset.univ.filter (fun i => e i ≠ 2)
      3876 ≤ S.card ∧
        (S.card = 3876 → ∀ i ∈ S, i ≠ u → e i = -12)) := by
  classical
  intro I _ e u hcard heu hsum1 hsum2
  dsimp only
  let S : Finset I := Finset.univ.filter (fun i => e i ≠ 2)
  let d : I → ℚ := fun i => 2 - e i
  have hd1 : (∑ i : I, d i) = 54312 := by
    have h : (∑ i : I, d i) = (∑ _ : I, (2 : ℚ)) - (∑ i : I, e i) := by
      simp [d, Finset.sum_sub_distrib]
    rw [h, Finset.sum_const, Finset.card_univ, hcard, hsum1]
    norm_num
  have hd2 : (∑ i : I, d i ^ 2) = 763344 := by
    have h : (∑ i : I, d i ^ 2) =
        (∑ _ : I, (4 : ℚ)) - 4 * (∑ i : I, e i) + (∑ i : I, e i ^ 2) := by
      have hexp : ∀ i : I, d i ^ 2 = (4 : ℚ) - 4 * e i + e i ^ 2 := fun i => by
        dsimp only [d]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h, Finset.sum_const, Finset.card_univ, hcard, hsum1, hsum2]
    norm_num
  have hS1 : (∑ i ∈ S, d i) = 54312 := by
    rw [← hd1]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    have hei : e i = 2 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    dsimp only [d]
    linarith
  have hS2 : (∑ i ∈ S, d i ^ 2) = 763344 := by
    rw [← hd2]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    have hei : e i = 2 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    dsimp only [d]
    rw [hei]
    norm_num
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by linarith⟩
  let T : Finset I := S.erase u
  have hTcard : T.card + 1 = S.card := Finset.card_erase_add_one huS
  have hT1 : (∑ i ∈ T, d i) = 54250 := by
    have h := Finset.add_sum_erase S d huS
    have hdu : d u = 62 := by dsimp only [d]; linarith
    linarith
  have hT2 : (∑ i ∈ T, d i ^ 2) = 759500 := by
    have h := Finset.add_sum_erase S (fun i => d i ^ 2) huS
    have hdu2 : d u ^ 2 = 3844 := by dsimp only [d]; rw [heu]; norm_num
    linarith
  have hsq : (∑ i ∈ T, (d i - 14) ^ 2) = 196 * (T.card : ℚ) - 759500 := by
    have hexp : ∀ i : I, (d i - 14) ^ 2 = d i ^ 2 - 28 * d i + 196 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hT2, hT1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : (0 : ℚ) ≤ ∑ i ∈ T, (d i - 14) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (d i - 14))
  have hTge : 3875 ≤ T.card := by
    have hq : (3875 : ℚ) ≤ (T.card : ℚ) := by linarith
    exact_mod_cast hq
  have hScard_ge : 3876 ≤ S.card := by omega
  refine ⟨hScard_ge, ?_⟩
  intro hScard i hiS hiu
  have hScard' : S.card = 3876 := hScard
  have hT3875 : T.card = 3875 := by omega
  have hsum0 : (∑ j ∈ T, (d j - 14) ^ 2) = 0 := by
    rw [hsq, hT3875]
    norm_num
  have hiT : i ∈ T := Finset.mem_erase.mpr ⟨hiu, hiS⟩
  have hdi0 : (d i - 14) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j - 14))).mp hsum0 i hiT
  have hdi : d i = 14 := by nlinarith
  dsimp only [d] at hdi
  linarith
