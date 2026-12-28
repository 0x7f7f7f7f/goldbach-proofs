import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Rank

noncomputable section
namespace HcRanks

open Set
open scoped Classical

variable (p : ℕ) [Fact p.Prime] {h : ℕ} (x : Fin h → ℝ) (A : Finset (Fin h))

def band (ε : ℝ) (t : T p x) := Ico t.val ((1+ε)*t.val)

theorem point {i : Fin h} (hi : 0 < x i) (b : ℕ) :
    ∃ t : T p x, x i = (p : ℝ)^b * t.val := by
  have hp := pow_pos (base_pos p) b
  have he : x i = (p : ℝ)^b * (x i / (p : ℝ)^b) := (mul_div_cancel₀ _ hp.ne').symm
  exact ⟨⟨_, div_pos hi hp, i, b, he⟩, he⟩

variable {δ ε : ℝ}

omit [Fact p.Prime] in
theorem band_sep (hs : separated p x δ) (he : ε < δ)
    (t u : T p x) (htu : t.val < u.val) : (1+ε)*t.val ≤ u.val :=
  (mul_le_mul_of_nonneg_right (add_le_add_right he.le 1) t.property.1.le).trans (hs t u htu)

omit [Fact p.Prime] in
theorem disjoint_bands (hs : separated p x δ) (he : ε < δ) :
    Pairwise (Function.onFun Disjoint (band p x ε)) := by
  intro t u hne
  apply Set.disjoint_left.mpr
  intro w ht hu
  rcases lt_or_gt_of_ne (fun eq => hne (Subtype.ext eq) : t.val ≠ u.val) with h | h
  · exact ht.2.not_ge ((band_sep p x hs he t u h).trans hu.1)
  · exact hu.2.not_ge ((band_sep p x hs he u t h).trans ht.1)

theorem stationary (hs : separated p x δ) (he : ε < δ)
    (t : T p x) {w : ℝ} (hw : w ∈ band p x ε t) : k p x w = k p x t.val := by
  have ht := t.property.1
  have hwp := ht.trans_le hw.1
  refine le_antisymm (k_anti p x ht hwp hw.1) ?_
  intro i
  apply le_of_not_gt
  intro hlt
  have hc := (lt_k p x ht i _).mp hlt
  have hp := pow_pos (base_pos p) (k p x w i)
  obtain ⟨u, hu⟩ := point p x ((mul_pos hp ht).trans hc) (k p x w i)
  rw [hu] at hc
  have htu := lt_of_mul_lt_mul_left hc hp.le
  have hwu := hw.2.trans_le (band_sep p x hs he t u htu)
  exact (k_bound p x hwp i).not_gt ((mul_lt_mul_of_pos_left hwu hp).trans_eq hu.symm)

theorem k_increase (hA : ∀ i ∈ A, 0 < x i) (he : 0 < ε) {w : ℝ} (hw : 0 < w) :
    k p x w ≤ k p (Y x A ε) w := by
  intro i
  apply le_of_not_gt
  intro hlt
  have hle : x i ≤ Y x A ε i := by
    unfold Y
    split
    · rename_i hi
      exact le_mul_of_one_le_left (hA i hi).le (by linarith)
    · exact le_rfl
  exact ((lt_k p x hw i _).mp hlt).not_ge (hle.trans (k_bound p (Y x A ε) hw i))

theorem move (hA : ∀ i ∈ A, 0 < x i) (hpδ : 1 + δ ≤ p) (hs : separated p x δ)
    (hε : 0 < ε) (he : ε < δ) (t : T p x) {w : ℝ} (hw : w ∈ band p x ε t) :
    k p (Y x A ε) w = raised p x A t := by
  have ht := t.property.1
  have hwp := ht.trans_le hw.1
  have hle := k_increase p x A hA hε hwp
  rw [stationary p x hs he t hw] at hle
  funext i
  let b := k p x t.val i
  have hb : x i ≤ (p : ℝ)^b * t.val := k_bound p x ht i
  have hpos := pow_pos (base_pos p) b
  have htop : ∀ n : ℕ, Y x A ε i ≤ (p : ℝ)^n * w → k p (Y x A ε) w i ≤ n :=
    fun n hn => le_of_not_gt fun h => ((lt_k p (Y x A ε) hwp i n).mp h).not_ge hn
  unfold raised
  split
  · rename_i hi
    have heq : x i = (p : ℝ)^b * t.val := hi.2
    apply le_antisymm
    · apply htop
      rw [Y, ite_eq_left hi.1, heq, pow_succ, mul_left_comm]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ((add_le_add_right he.le 1).trans hpδ) hw.1 ht.le (base_pos p).le)
        hpos.le
    · apply Nat.succ_le_of_lt
      apply (lt_k p (Y x A ε) hwp i b).mpr
      rw [Y, ite_eq_left hi.1, heq, mul_left_comm (1+ε)]
      exact mul_lt_mul_of_pos_left hw.2 hpos
  · rename_i hi
    refine le_antisymm (htop b ?_) (hle i)
    by_cases ha : i ∈ A
    · obtain ⟨u, hu⟩ := point p x (hA i ha) b
      have hlt : x i < (p : ℝ)^b * t.val := lt_of_le_of_ne hb (fun eq => hi ⟨ha, eq⟩)
      rw [hu] at hlt
      have hut := lt_of_mul_lt_mul_left hlt hpos.le
      rw [Y, ite_eq_left ha, hu, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((band_sep p x hs he u t hut).trans hw.1) hpos.le
    · rw [Y, ite_eq_right ha]
      exact hb.trans (mul_le_mul_of_nonneg_left hw.1 hpos.le)

theorem outside (hA : ∀ i ∈ A, 0 < x i) (hε : 0 < ε)
    {w : ℝ} (hw : 0 < w) (hout : w ∉ ⋃ t, band p x ε t) :
    k p (Y x A ε) w = k p x w := by
  refine le_antisymm ?_ (k_increase p x A hA hε hw)
  intro i
  apply le_of_not_gt
  intro hlt
  have hy := (lt_k p (Y x A ε) hw i _).mp hlt
  have hb := k_bound p x hw i
  by_cases ha : i ∈ A
  · obtain ⟨u, hu⟩ := point p x (hA i ha) (k p x w i)
    rw [Y, ite_eq_left ha, hu, mul_left_comm (1+ε)] at hy
    rw [hu] at hb
    have hp := pow_pos (base_pos p) (k p x w i)
    exact hout (mem_iUnion.mpr ⟨u, le_of_mul_le_mul_left hb hp,
      lt_of_mul_lt_mul_left hy hp.le⟩)
  · rw [Y, ite_eq_right ha] at hy
    exact hy.not_ge hb

end HcRanks
