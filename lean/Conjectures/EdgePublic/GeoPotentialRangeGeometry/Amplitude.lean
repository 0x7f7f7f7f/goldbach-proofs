import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Near

noncomputable section
open Finset
namespace PotentialRange

variable {d N : ℕ}

private theorem amplitude_unit {s h a : ℝ} {x : Fin N → Point d} {o : Point d}
    (hs : s ≠ 0) (hh : 0 < h) (ha : Anchor s h x o a) :
    Anchor s 1 x o (a / h^s) := by
  have hpow := Real.rpow_pos_of_pos hh s
  have hkernel (r : ℝ) (hr : 0 ≤ r) :
      kernel s (r/h) = h^s * kernel s (r/1) := by
    simp only [kernel, ite_eq_right hs, div_one, Real.div_rpow hr hh.le,
      Real.rpow_neg hh.le, div_inv_eq_mul]
    split_ifs <;> ring
  have hpen (r : ℝ) (hr : 0 ≤ r) :
      penalty s (r/h) = h^s * penalty s (r/1) := by
    simp only [penalty, ite_eq_right hs, div_one, ← mul_div_assoc,
      Real.div_rpow (show 0 ≤ 2*r by positivity) hh.le, Real.rpow_neg hh.le, div_inv_eq_mul]
    split_ifs <;> ring
  constructor
  · intro i
    have hsc : scaled s h x i (x i) = h^s * scaled s 1 x i (x i) := by
      unfold scaled
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : i = j
      · simp [hj]
      · simpa only [ite_eq_right hj] using
          hkernel (chord (x i) (x j)) (chord_nn _ _)
    have h := ha.1 i
    rw [hsc, hpen _ (chord_nn _ _)] at h
    rw [sub_le_comm, le_div_iff₀ hpow]
    linarith only [h]
  · intro y hy hf
    have ht : total s h x y = h^s * total s 1 x y := by
      unfold total
      rw [mul_sum]
      exact sum_congr rfl fun j _ => hkernel _ (chord_nn y (x j))
    have h := ha.2 y hy hf
    rw [ht, hpen _ (chord_nn _ _)] at h
    rw [le_sub_comm, div_le_iff₀ hpow]
    linarith only [h]

private theorem amplitude_scale (s h a : ℝ) (N : ℕ) :
    amplitude s h a N = amplitude s 1 (a / h^s) N := by
  simp only [amplitude, Real.one_rpow, mul_one]
  split_ifs <;> ring

private theorem amplitude_lower_pos {s a : ℝ} {x : Fin N → Point d} {o : Point d}
    (hs : 0 < s) (hn : 2 ≤ N) (hb : best s x) (ha : Anchor s 1 x o a) :
    ((2:ℝ)^(-s))/2 * N ≤ a := by
  let i : Fin N := ⟨0, by omega⟩
  let c := (2:ℝ)^(-s)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hsum : (N:ℝ)*c - c ≤ scaled s 1 x i (x i) := by
    calc
      _ = ∑ j : Fin N, (c - if i = j then c else 0) := by
        simp [sum_sub_distrib, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        by_cases he : i = j
        · simp [he]
        have hdist := chord_pos ((hb.1.2 hs.le).ne he)
        simpa only [ite_eq_right he, sub_zero, kernel, ite_eq_left hs, div_one, c] using
          Real.rpow_le_rpow_of_nonpos hdist (chord_upper (hb.1.1 i) (hb.1.1 j))
            (neg_nonpos.mpr hs.le)
  have hpin : scaled s 1 x i (x i) ≤ a := by
    simpa [penalty, hs, sub_nonpos] using ha.1 i
  change c/2 * N ≤ a
  linarith only [hsum, hpin, mul_le_mul_of_nonneg_right hn' hc]

private theorem amplitude_upper_pos {s : ℝ} (hs : 0 < s) (hsd : s < (d:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x : Fin N → Point d} {o : Point d} {a : ℝ},
      best s x → sphere o → Anchor s 1 x o a → a ≤ C * (N:ℝ) := by
  obtain ⟨C, hC, hnear⟩ := near_average hs.le hsd
  refine ⟨C, hC, ?_⟩
  intro n x o a hb ho ha
  obtain ⟨y, hy, _, hf, hsum⟩ :=
    hnear zero_lt_one (by norm_num) o ho x hb.1.1 univ
  have hpin : a ≤ total s 1 x y := by
    simpa [penalty, hs, sub_nonneg] using ha.2 y hy (fun _ => hf)
  exact hpin.trans (by simpa [total] using hsum)

private theorem amplitude_penalty {s : ℝ} (hs : s < 0) {o y : Point d}
    (ho : sphere o) (hy : sphere y) :
    penalty s (chord o y/1) ≤ (4:ℝ)^(-s) := by
  simp only [penalty, ite_eq_right hs.not_gt, ite_eq_right hs.ne, div_one]
  exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (chord_nn _ _))
    (by linarith only [chord_upper ho hy]) (neg_pos.mpr hs).le

private theorem amplitude_upper_neg {s a : ℝ} {x : Fin N → Point d} {o : Point d}
    (hs : s < 0) (hn : 2 ≤ N) (hb : best s x) (ho : sphere o) (ha : Anchor s 1 x o a) :
    -a ≤ (2*(4:ℝ)^(-s)) * N := by
  let i : Fin N := ⟨0, by omega⟩
  let c := (4:ℝ)^(-s)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hsum : (N:ℝ)*(-c) ≤ scaled s 1 x i (x i) := by
    calc
      _ = ∑ _ : Fin N, -c := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        by_cases he : i = j
        · simpa [he] using neg_nonpos.mpr hc
        · simp only [ite_eq_right he, kernel, div_one, ite_eq_right hs.not_gt, ite_eq_right hs.ne]
          exact neg_le_neg (Real.rpow_le_rpow (chord_nn _ _)
            (le_trans (chord_upper (hb.1.1 i) (hb.1.1 j)) (by norm_num)) (neg_pos.mpr hs).le)
  change -a ≤ (2*c) * N
  have hpen : penalty s (chord o (x i)/1) ≤ c := amplitude_penalty hs ho (hb.1.1 i)
  linarith only [hsum, ha.1 i, hpen, hc, mul_le_mul_of_nonneg_right hn' hc]

private theorem amplitude_lower_neg {s a : ℝ} {x : Fin N → Point d} {o : Point d}
    (hs : s < 0) (hn : 8 * (4:ℝ)^(-s) ≤ N)
    (ho : sphere o) (ha : Anchor s 1 x o a) :
    (1/4 : ℝ) * N ≤ -a := by
  have ho' : sphere (-o) := by simpa [sphere] using ho
  have hdiam : chord o (-o) = 2 := by
    have hdot : dot o (-o) = -1 := by
      simpa [dot, mul_neg, ← pow_two] using congrArg Neg.neg (show ∑ i, (o i)^2 = 1 from ho)
    have he := chord_sq_dot ho ho'
    rw [hdot] at he
    nlinarith only [he, chord_nn o (-o)]
  have low (y : Point d) (hy : sphere y) :
      a ≤ total s 1 x y + (4:ℝ)^(-s) := by
    linarith only [ha.2 y hy (fun h => (hs.not_ge h).elim), amplitude_penalty hs ho hy]
  have hsum : total s 1 x o + total s 1 x (-o) ≤ -(N:ℝ) := by
    unfold total
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ : Fin N, (-1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        simp only [kernel, div_one, ite_eq_right hs.not_gt, ite_eq_right hs.ne]
        have ht := chord_tri o (x j) (-o)
        rw [hdiam, chord_symm (x j) (-o)] at ht
        rcases le_or_gt 1 (chord o (x j)) with h | h
        · linarith only [Real.one_le_rpow h (neg_pos.mpr hs).le,
            Real.rpow_nonneg (chord_nn (-o) (x j)) (-s)]
        · have h' : 1 ≤ chord (-o) (x j) := by linarith only [h, ht]
          linarith only [Real.one_le_rpow h' (neg_pos.mpr hs).le,
            Real.rpow_nonneg (chord_nn o (x j)) (-s)]
      _ = _ := by simp
  linarith only [low o ho, low (-o) ho', hsum, hn]

/-- Anchors have the correct order and sign without a limit theorem at large scales.
In the negative case a test at two antipodes suffices. -/
theorem amplitude_bounds {s : ℝ} (hsd : s < (d:ℝ)) : AnchorSize d s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · obtain ⟨n₀, h₀⟩ := exists_nat_gt (8*(4:ℝ)^(-s))
    refine ⟨1/4, 2*(4:ℝ)^(-s), by norm_num, by positivity, max 2 n₀, ?_⟩
    intro n hn x h a o hb hh ho ha
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn' : 8*(4:ℝ)^(-s) ≤ n :=
      h₀.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hau := amplitude_unit hs.ne hh ha
    rw [amplitude_scale]
    simp only [amplitude, ite_eq_right hs.ne, ite_eq_left hs, Real.one_rpow, mul_one]
    exact ⟨(le_div_iff₀ hnp).mpr (amplitude_lower_neg hs hn' ho hau),
           (div_le_iff₀ hnp).mpr (amplitude_upper_neg hs hn2 hb ho hau)⟩
  · subst s
    refine ⟨1, 1, zero_lt_one, zero_lt_one, 0, ?_⟩
    intros
    simp [amplitude]
  · obtain ⟨C, hC, hbound⟩ := amplitude_upper_pos hs hsd
    refine ⟨((2:ℝ)^(-s))/2, C, by positivity, hC, 2, ?_⟩
    intro n hn x h a o hb hh ho ha
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hau := amplitude_unit hs.ne' hh ha
    rw [amplitude_scale]
    simp only [amplitude, ite_eq_right hs.ne', ite_eq_right hs.not_gt, Real.one_rpow, mul_one]
    exact ⟨(le_div_iff₀ hnp).mpr (amplitude_lower_pos hs hn hb hau),
           (div_le_iff₀ hnp).mpr (hbound hb ho hau)⟩

end PotentialRange
end
