import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs
noncomputable section
namespace Pic
open Filter Topology
open scoped Classical

private def indices (m : ℕ) := (Finset.range (m+1)).filter (fun n => 2*n ≤ m)

private theorem cardSum (m k : ℕ) :
    (∑ n ∈ indices m, (parts k (m-2*n)).card) ≤ (m+1)^k := by
  have hd : (indices m : Set ℕ).PairwiseDisjoint (fun n => parts k (m-2*n)) := by
    intro i hi j hj hn
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have h1 := (Finset.mem_filter.mp hs).2
    have h2 := (Finset.mem_filter.mp ht).2
    omega
  rw [← Finset.card_biUnion hd]
  refine le_trans (Finset.card_le_card (t := (Finset.range (m+1)).powersetCard k) ?_) ?_
  · intro S hS
    obtain ⟨n,_,hn⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hn).1
    refine Finset.mem_powersetCard.mpr ⟨?_,hc⟩
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp (hs hi)).1
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.card_powersetCard,Finset.card_range]
    exact Nat.choose_le_pow _ _

private theorem major {m k : ℕ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {D : ℝ}
    (hd : 0 ≤ D) (he : ∀ n, n ≤ m → w n ≤ D) :
    (∑ n ∈ indices m, w n ^ 2 * ∑ S ∈ parts k (m-2*n), ∏ i ∈ S, w i) ≤
      ((m:ℝ)+1)^k * D^(k+2) := by
  calc
    _ ≤ ∑ n ∈ indices m, ((parts k (m-2*n)).card:ℝ) * D^(k+2) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro S hs
      obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
      rw [pow_add, mul_comm (D^k)]
      apply mul_le_mul (pow_le_pow_left₀ (hw n) (he n (Nat.le_of_lt_succ
        (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))) 2) _ (Finset.prod_nonneg fun i _ => hw i)
        (sq_nonneg D)
      rw [← hc, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun i _ => hw i)
      intro i hi
      have := Finset.mem_range.mp (Finset.mem_filter.mp (ht hi)).1
      exact he i (by omega)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast cardSum m k

theorem error {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (k p : ℕ)
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, w n ≤ C * (n:ℝ)^p)
    (he : ∀ m : ℕ, 0 ≤ multW (first w) (sumW w (k+1)) m - sumW w (k+2) m ∧
    multW (first w) (sumW w (k+1)) m - sumW w (k+2) m ≤
      ((k+1).factorial:ℝ) * ∑ n ∈ indices m, w n ^ 2 * ∑ S ∈ parts k (m-2*n), ∏ i ∈ S, w i) :
    Tendsto (fun m : ℕ => (multW (first w) (sumW w (k+1)) m - sumW w (k+2) m) /
      (m:ℝ)^(p+deg p (k+1)+1)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := hh
  let D := ((k+1).factorial:ℝ) * 2^k * C^(k+2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := D) |>.div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall (fun m => div_nonneg (he m).1 (by positivity))) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have heq : p + deg p (k+1) + 1 = (k + p * (k+2))+1 := by
    unfold deg
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.add_sub_assoc (Nat.succ_pos p),Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    ring
  have sz : ∀ i : ℕ, i ≤ m → w i ≤ C * (m:ℝ)^p := by
    intro i hi
    exact (hb i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi) _) hc.le)
  rw [heq]
  refine (div_le_div_of_nonneg_right ((he m).2.trans (mul_le_mul_of_nonneg_left
    (major (k:=k) hw (by positivity) sz) (by positivity))) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show (m:ℝ)+1 ≤ 2*m by linarith) k) (by positivity)) (by positivity)) (by positivity)).trans ?_
  unfold D
  rw [pow_succ (m:ℝ) (k+p*(k+2)), pow_add (m:ℝ) k, pow_mul (m:ℝ), mul_pow, mul_pow]
  apply le_of_eq
  field_simp

end Pic
