import Conjectures.TriangleLogSaving.Zk02.Defs

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace StableZ

private lemma sine_lower {l a : ℝ} (hl : 0 < l) (ha : l * a = π)
    (t : ℝ) (ht : a ≤ t) (ht' : t ≤ π - a) :
    2 ≤ l * Real.sin t := by
  have hp : 0 < a := pos_of_mul_pos_right (ha.symm ▸ Real.pi_pos) hl.le
  have aux (s : ℝ) (hs : a ≤ s) (hs' : s ≤ π / 2) : 2 ≤ l * Real.sin s := by
    calc
      2 = l * (2 / π * a) := by
        rw [mul_left_comm, ha, div_mul_cancel₀ _ Real.pi_ne_zero]
      _ ≤ l * (2 / π * s) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin (hp.le.trans hs) hs') hl.le
  rcases le_total t (π/2) with h|h
  · exact aux t ht h
  · rw [← Real.sin_pi_sub t]
    exact aux _ (by linarith) (by linarith)

/- Away from the two extreme nodes both sine factors in the
cosine difference are bounded below by the first grid sine. -/
private lemma interior {l a x : ℝ} (hl : 0 < l) (ha : l * a = π)
    (hx : 3*a ≤ x) (hx' : x ≤ 2*π - 3*a) :
    let D := Real.cos a - Real.cos x
    0 ≤ D ∧ 1 ≤ l^2 * D ∧ |Real.sin x| ≤ l * D := by
  intro D
  let u := (x+a)/2
  let v := (x-a)/2
  have ha0 : 0 < a := pos_of_mul_pos_right (ha.symm ▸ Real.pi_pos) hl.le
  have hu := sine_lower hl ha u (by unfold u; linarith) (by unfold u; linarith)
  have hv := sine_lower hl ha v (by unfold v; linarith) (by unfold v; linarith)
  have hu0 : 0 < Real.sin u := pos_of_mul_pos_right (by linarith : 0 < l * Real.sin u) hl.le
  have hv0 : 0 < Real.sin v := pos_of_mul_pos_right (by linarith : 0 < l * Real.sin v) hl.le
  have h1 : a = u-v := by unfold u v; ring
  have h2 : x = u+v := by unfold u v; ring
  have hd : D = 2 * Real.sin u * Real.sin v := by
    unfold D
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [hd]
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [mul_le_mul hu hv (by norm_num) (by positivity)]
  · rw [h2]
    apply (Real.abs_sin_add_le u v).trans
    rw [abs_of_pos hu0, abs_of_pos hv0]
    linarith only [mul_le_mul_of_nonneg_right hu hv0.le, mul_le_mul_of_nonneg_right hv hu0.le,
      hu0, hv0]

theorem angular : ∀ L : ℕ, 6 ≤ L → ∀ j ∈ Finset.range L, ∀ k : ℕ,
    let a := π/(L:ℝ)
    let x := node L j
    let D := Real.cos a - Real.cos x
    (0 ≤ D ∧ D ≤ 2) ∧
    |Real.cos ((k:ℝ)*x) - Real.cos ((k:ℝ)*a)| ≤ 4*(L:ℝ)^2*D ∧
    |Real.sin ((k:ℝ)*x) - (Real.sin ((k:ℝ)*a)/Real.sin a)*Real.sin x| ≤ 4*(L:ℝ)^2*D := by
  intro L hL j hj k a x D
  have hl : (6:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith
  have ha : (L:ℝ) * a = π := by unfold a; field_simp
  have hpos : 0 < a := by unfold a; positivity
  have hsa := sine_lower hp ha a le_rfl (by nlinarith)
  have hs : 0 < Real.sin a := pos_of_mul_pos_right (by linarith : 0 < L * Real.sin a) hp.le
  have hx : x = (2 * (j:ℝ) + 1) * a := rfl
  have hjL := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · have he : x = a := by simp [hx, hj0]
    unfold D
    simp [he, div_mul_cancel₀ _ hs.ne']
  by_cases hj1 : j+1 = L
  · have he : x = 2 * π - a := by
      have hj' : (j:ℝ)+1 = L := by exact_mod_cast hj1
      rw [hx, ← ha, ← hj']
      ring
    have hk : (k:ℝ)*x = k*(2*π) - k*a := by rw [he]; ring
    unfold D
    rw [hk, Real.cos_nat_mul_two_pi_sub, Real.sin_nat_mul_two_pi_sub,
      he, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg, div_mul_cancel₀ _ hs.ne']
    simp
  have hjp : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjb : (j:ℝ)+2 ≤ L := by exact_mod_cast (show j+2 ≤ L by omega)
  have lo : 3*a ≤ x := by rw [hx]; nlinarith
  have hi : x ≤ 2*π - 3*a := by rw [hx, ← ha]; nlinarith
  obtain ⟨hd, hd1, hd2⟩ := interior hp ha lo hi
  refine ⟨⟨hd, ?_⟩, ?_, ?_⟩
  · unfold D
    linarith [Real.cos_le_one a, Real.neg_one_le_cos x]
  · apply (abs_sub _ _).trans
    unfold D
    linarith only [hd1, Real.abs_cos_le_one (k*x), Real.abs_cos_le_one (k*a)]
  · have ratio : |Real.sin (k*a)/Real.sin a| ≤ (L:ℝ) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      linarith only [Real.abs_sin_le_one (k*a), hsa]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    unfold D
    linarith only [hd1, Real.abs_sin_le_one (k*x),
      mul_le_mul ratio hd2 (abs_nonneg _) hp.le]

end StableZ
