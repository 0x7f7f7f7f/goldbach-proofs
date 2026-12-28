import Conjectures.TriangleLogSaving.Bv02.Interpolate
import Conjectures.TriangleLogSaving.Bv02.Gap
import Conjectures.TriangleLogSaving.Bv02.JetBound
import Conjectures.TriangleLogSaving.Bv02.Separate

open Finset

namespace BV

private theorem norm_winner {d M : ℕ} (hM : 1 ≤ M) {c : ℝ} (J : ℕ → ℕ → ℝ)
    (sep : ∀ m : ℕ → ℝ, m 0 = 0 → (∀ k, |m k| ≤ 1) →
      1 ≤ ∑ k ∈ range d, |m k| →
      ∃ n ∈ Icc 1 M, c ≤ |∑ k ∈ range d, J n k * m k|)
    (u : ℕ → ℝ) (hu : u 0 = 0) (t : ℕ) (ht : t ∈ range d)
    (hmax : ∀ k ∈ range d, |u k| ≤ |u t|) :
    ∃ n ∈ Icc 1 M, c * |u t| ≤ |∑ k ∈ range d, J n k * u k| := by
  by_cases hz : |u t| = 0
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hM⟩, by rw [hz, mul_zero]; exact abs_nonneg _⟩
  have hpos := lt_of_le_of_ne (abs_nonneg (u t)) (Ne.symm hz)
  let m := fun k => if k < d then u k / |u t| else 0
  have hle (k : ℕ) : |m k| ≤ 1 := by
    unfold m
    split
    · next h =>
      rw [abs_div, abs_abs]
      exact (div_le_one hpos).mpr (hmax k (mem_range.mpr h))
    · simp
  have hone : 1 ≤ ∑ k ∈ range d, |m k| := by
    have he : |m t| = 1 := by
      rw [show m t = u t / |u t| by simp [m, mem_range.mp ht], abs_div, abs_abs, div_self hz]
    exact he.ge.trans (single_le_sum (f := fun k => |m k|) (fun _ _ => abs_nonneg _) ht)
  obtain ⟨n, hn, hn'⟩ := sep m (by simp [m, hu]) hle hone
  refine ⟨n, hn, (mul_le_mul_of_nonneg_right hn' hpos.le).trans_eq ?_⟩
  rw [← abs_of_pos hpos, ← abs_mul]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_assoc, show m k = u k / |u t| by simp [m, mem_range.mp hk], div_mul_cancel₀ _ hz]

private theorem replace_coeffs {d : ℕ} {D E : ℝ}
    (u p q : ℕ → ℝ) (hu : ∀ k ∈ range d, |u k| ≤ D)
    (hp : ∀ k < d, |p k - q k| ≤ E) :
    |∑ k ∈ range d, q k * u k| - |∑ k ∈ range d, p k * u k| ≤ d * E * D := by
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ #(range d) • (E * D) := by
      apply sum_le_card_nsmul
      intro k hk
      rw [← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (hp k (mem_range.mp hk)) (hu k hk)
        (abs_nonneg _) ((abs_nonneg _).trans (hp k (mem_range.mp hk)))
    _ = _ := by rw [card_range, nsmul_eq_mul, mul_assoc]

private theorem sum_poly {s d : ℕ} (x : Fin s → ℝ) (f : ℝ → ℝ) (p : ℕ → ℝ)
    (h : ∀ i, f (x i) = ∑ k ∈ range d, p k * x i ^ k) :
    ∑ i, f (x i) = ∑ k ∈ range d, p k * ∑ i, x i ^ k := by
  simp_rw [h]
  rw [sum_comm]
  simp_rw [mul_sum]

theorem lower (s : ℕ) (hs : 0 < s) (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (h1 : 0 < (W 1).re) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧
    ∀ M : ℕ, M₀ ≤ M → ∀ x y : Fin s → ℝ,
      (Monotone x ∧ ∀ i, |x i| ≤ r) → (Monotone y ∧ ∀ i, |y i| ≤ r) →
      ∀ i, ∃ n ∈ Icc 1 M,
      c * |x i - y i| ^ s ≤
        |(∑ j, obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) (x j)) -
           ∑ j, obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) (y j)| := by
  let d := 2 * s
  have hd : 0 < d := by unfold d; omega
  obtain ⟨G, hG, hg⟩ := gap s hs
  obtain ⟨K, hK, hinter⟩ := interpolate d hd
  obtain ⟨B, hB, hb⟩ := jet_bound W hw d
  obtain ⟨c, hc, M₀, h₀, hsep⟩ := separate d W hw h1
  let r : ℝ := min 1 (c / 2 / (d * K * B))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have small : (d : ℝ) * (K * r * B) ≤ c / 2 := by
    rw [show (d : ℝ) * (K * r * B) = r * (d * K * B) by ring]
    exact (le_div_iff₀ (by positivity : 0 < (d : ℝ) * K * B)).mp (min_le_right _ _)
  refine ⟨r, c / 2 / G, hr, hr1, by positivity, M₀, h₀, ?_⟩
  intro M hM x y hx hy i
  let u := fun k : ℕ => (∑ j, x j ^ k) - ∑ j, y j ^ k
  have hu : u 0 = 0 := by simp [u]
  obtain ⟨t, ht, hmax⟩ := exists_max_image (range d) (fun k => |u k|)
    ⟨0, mem_range.mpr hd⟩
  have hgap : |x i - y i|^s ≤ G * |u t| :=
    hg x y hx.1 hy.1 (fun j => (hx.2 j).trans hr1) (fun j => (hy.2 j).trans hr1)
      _ (abs_nonneg _) (fun k _ hk => hmax k (mem_range.mpr (by unfold d; omega))) i
  let J := fun n k : ℕ => jet W k (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) 0 /
    (k.factorial : ℝ)
  obtain ⟨n, hn, hn'⟩ := norm_winner (h₀.trans hM) J (hsep M hM) u hu t ht hmax
  refine ⟨n, hn, ?_⟩
  let f := obs W (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n))
  let S := univ.image x ∪ univ.image y
  have hS : S.card ≤ d := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp [d, two_mul]
  have hrad : ∀ z ∈ S, |z| ≤ r := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hx.2 j
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hy.2 j
  have hder (z : ℝ) (hz : |z| ≤ r) : |iteratedDeriv d f z| ≤ B :=
    hb M n (h₀.trans hM) (mem_Icc.mp hn).2 d le_rfl z (hz.trans hr1)
  obtain ⟨p, hp, hp'⟩ := hinter r B hr hr1 hB.le f (smooth W hw d _ _ _ _) hder S hS hrad
  have hsum : (∑ j, f (x j)) - ∑ j, f (y j) = ∑ k ∈ range d, p k * u k := by
    rw [sum_poly (d := d) x f p (fun j => hp _ (mem_union_left _ (mem_image_of_mem x (mem_univ j)))),
        sum_poly (d := d) y f p (fun j => hp _ (mem_union_right _ (mem_image_of_mem y (mem_univ j)))),
        ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  have herr := (replace_coeffs (d := d) (D := |u t|) (E := K*r*B) u p (J n) hmax hp').trans
    (mul_le_mul_of_nonneg_right small (abs_nonneg _))
  change c / 2 / G * |x i - y i| ^ s ≤ |(∑ j, f (x j)) - ∑ j, f (y j)|
  rw [hsum]
  calc
    _ ≤ c / 2 / G * (G * |u t|) := mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = c / 2 * |u t| := by rw [← mul_assoc, div_mul_cancel₀ _ hG.ne']
    _ ≤ _ := by linarith only [hn', herr]

end BV
