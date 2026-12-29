import Conjectures.TriangleLogSaving.Wp02.Weak
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

private def q : ℝ := 19/20

private theorem q0 : 0 < q := by norm_num [q]
private theorem q1 : q < 1 := by norm_num [q]

private theorem attenuate {L t b : ℝ} (hl : 0 ≤ L) (ht : 0 < t) (hb : 0 < b) (hb' : b ≤ 1) :
    D L (t/b^2) ≤ b * D L t := by
  unfold D
  rw [Real.sqrt_div ht.le, Real.sqrt_sq hb.le,div_pow,div_div_eq_mul_div,
    div_div_eq_mul_div, mul_add]
  have hi : (b^2)^2 ≤ b := by
    nlinarith [show b^3 ≤ 1 from pow_le_one₀ hb.le hb', mul_le_mul_of_nonneg_left
      (show b^3 ≤ 1 from pow_le_one₀ hb.le hb') hb.le]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · exact le_of_eq (by ring)

private theorem sumQ (s : Finset ℕ) : (∑ i ∈ s, q^i) ≤ 20 := by
  have h := hasSum_geometric_of_lt_one q0.le q1
  refine (h.summable.sum_le_tsum s (fun _ _ => pow_nonneg q0.le _)).trans ?_
  rw [h.tsum_eq]
  norm_num [q]

private theorem poly (d : ℕ) : Summable (fun i : ℕ => ((i:ℝ)+1)^d*q^i) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos q0]; exact q1)
  have h' := (summable_nat_add_iff 1).mpr h
  refine (h'.div_const q).congr ?_
  intro i
  push_cast
  rw [pow_succ]
  field_simp [q0.ne']

def geoC (d : ℕ) : ℝ := 400 * ∑' i : ℕ, ((i:ℝ)+1)^d*q^i

theorem geo_one (d : ℕ) : 1 ≤ geoC d := by
  have h := (poly d).sum_le_tsum ({0} : Finset ℕ)
    (fun i _ => mul_nonneg (by positivity) (pow_nonneg q0.le _))
  unfold geoC
  simp at h
  linarith

theorem mix {s : Finset ℕ} {L K : ℝ} (d : ℕ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (u : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ i : ℕ, Wk L (s.filter fun j => i ∈ u j) (f i) (K*((i:ℝ)+1)^d)) :
    Wk L s (fun j => ∑ i ∈ u j, (3/4:ℝ)^i * f i j) (geoC d * K) := by
  intro t ht
  let b (i : ℕ) := (t/20)/(q^i)^2
  let E (i : ℕ) := (s.filter fun j => i ∈ u j).filter fun j => b i < f i j
  have sub : s.filter (fun j => t < ∑ i ∈ u j, (3/4:ℝ)^i * f i j) ⊆
      (s.biUnion u).biUnion E := by
    intro j hj
    obtain ⟨hs,hj'⟩ := Finset.mem_filter.mp hj
    by_contra hn
    apply hj'.not_ge
    calc
      _ ≤ ∑ i ∈ u j, (t/20)*q^i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have he : f i j ≤ b i := le_of_not_gt fun hf => hn
          (Finset.mem_biUnion.mpr ⟨i,Finset.mem_biUnion.mpr ⟨j,hs,hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,hi⟩,hf⟩⟩)
        have hq : 0 < q^i := pow_pos q0 _
        refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (3/4:ℝ)^i)).trans ?_
        refine (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (show (3/4:ℝ) ≤ q^3 by norm_num [q]) i)
          (show 0 ≤ b i by unfold b; positivity)).trans_eq ?_
        unfold b
        rw [← pow_mul, mul_comm 3, pow_mul]
        field_simp
      _ ≤ t := by
        rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (sumQ (u j)) ht.le]
  have cnt := (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
  apply le_trans (b := ∑ i ∈ s.biUnion u, ((E i).card : ℝ))
  · unfold count
    exact_mod_cast cnt
  calc
    _ ≤ ∑ i ∈ s.biUnion u, ((i:ℝ)+1)^d * q^i * (K * D L (t/20)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hq : 0 < q^i := pow_pos q0 _
      have he := attenuate hL (show 0 < t/20 by positivity) hq (pow_le_one₀ q0.le q1.le)
      exact ((h i (b i) (by unfold b; positivity)).trans
        (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hs := (poly d).sum_le_tsum (s.biUnion u)
        (fun i _ => mul_nonneg (by positivity) (pow_nonneg q0.le _))
      refine (mul_le_mul hs (mul_le_mul_of_nonneg_left
        (Dscale hL ht (by norm_num : (1:ℝ) ≤ 20)) hK)
        (mul_nonneg hK (Dnn hL (by positivity))) (tsum_nonneg fun i =>
          mul_nonneg (by positivity) (pow_nonneg q0.le _))).trans_eq ?_
      unfold geoC
      ring

end WLo
