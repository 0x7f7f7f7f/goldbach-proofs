import Conjectures.TriangleLogSaving.Bv03.Synthesis

open Finset
noncomputable section
namespace BG3

private theorem trivial_corr {d r M : ℕ} (hd : 0 < d)
    (χ : Fin r → Fin d → ℂ) (π : Fin r) (v : ℝ) (h : v = 0 ∧ ∀ g, χ π g = 1)
    (hM : 1 ≤ M) (f : ℕ → ℂ) :
    corr d M f (probe hd χ π v) = 0 := by
  have hm : 0 < M := hM
  have hp : probe hd χ π v = fun _ => 1 := by
    funext n
    simp [probe,osc,h.1,h.2]
  have hc : avg d M (fun _ => 1) = 1 := by
    have hn : (d:ℂ) * M ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
      (Nat.cast_ne_zero.mpr hm.ne')
    simp [avg, Nat.card_Icc, hn]
  simp only [hp, corr, mul_one, hc, sub_self]

private theorem corr_error {d r M : ℕ} (hd : 0 < d) [Group (Fin d)]
    {l : Fin r → ℕ} {χ : Fin r → Fin d → ℂ} (hc : chars l χ) (hM : 1 ≤ M)
    (i π : Fin r) (u v : ℝ) (B : ℝ) (hB : 0 ≤ B) (z : ℂ)
    (hp : ‖avg d M (probe hd χ π v)‖ ≤ B)
    (ha : ‖avg d M (fun n => atom hd χ i u n * probe hd χ π v n) - z‖ ≤
      B * loss v u) :
    ‖corr d M (atom hd χ i u) (probe hd χ π v) - z‖ ≤
      ((1 + d : ℝ) * B) * loss v u := by
  rw [corr,sub_right_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ha (mul_le_mul
    (avg_le hd hM _ (atom_le hd hc i u)) hp (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ ≤ B * loss v u + (d:ℝ) * B * loss v u :=
      (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_loss v u)))
    _ = _ := by ring

theorem centered {d r M : ℕ} (hd : 0 < d) [Group (Fin d)]
    (l : Fin r → ℕ) (χ : Fin r → Fin d → ℂ) (hc : chars l χ)
    (hM : 1 ≤ M) (π : Fin r) (k : ℝ → ℝ) (m : Fin r → ℝ → ℕ)
    (hm : ∀ i, (∀ g, χ i g = 1) → m i 0 = 0)
    (v δ B : ℝ) (hB : 0 ≤ B)
    (hδ : ∀ i u, 0 < m i u → u ≠ v → δ ≤ |u-v|)
    (hp : (v = 0 → ¬ ∀ g, χ π g = 1) → ‖avg d M (probe hd χ π v)‖ ≤ B)
    (ha : ∀ (i : Fin r) (u : ℝ), (u ≠ v → δ ≤ |u-v|) →
      ‖avg d M (fun n => atom hd χ i u n * probe hd χ π v n) -
        (if i = π then if u = v then (1:ℂ) else 0 else 0)‖ ≤ B * loss v u)
    (i : Fin r) (u : ℝ) :
    ‖corr d M (fun n => (coeff m k v i u : ℂ) * atom hd χ i u n) (probe hd χ π v) -
       (if i = π then if u = v then (coeff m k v π v : ℂ) else 0 else 0)‖ ≤
      ((1 + d : ℝ) * B) * weight m k v i u := by
  rw [corr_mul]
  have he : (if i = π then if u = v then (coeff m k v π v : ℂ) else 0 else 0) =
      (coeff m k v i u : ℂ) * (if i = π then if u = v then 1 else 0 else 0) := by
    by_cases hi : i = π <;> by_cases hu : u = v <;> simp [hi,hu]
  rw [he, ← mul_sub, norm_mul, Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg ..)]
  by_cases hz : m i u = 0
  · simp [weight,coeff,hz]
  have hh : v = 0 ∧ (∀ g, χ π g = 1) → ¬ (i = π ∧ u = v) := by
    rintro ⟨hv,hχ⟩ ⟨rfl,rfl⟩
    exact hz (hv.symm ▸ hm _ hχ)
  by_cases ht : v = 0 ∧ ∀ g, χ π g = 1
  · rw [trivial_corr hd χ π v ht hM]
    have hi : (if i = π then if u = v then (1:ℂ) else 0 else 0) = 0 := by
      by_cases hi : i = π
      · simp [hi, show u ≠ v from fun hu => hh ht ⟨hi,hu⟩]
      simp [hi]
    rw [hi,sub_self,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (weight_nn ..)
  refine (mul_le_mul_of_nonneg_left (corr_error hd hc hM i π u v B hB _
    (hp fun hv hχ => ht ⟨hv,hχ⟩) (ha i u (hδ i u (Nat.pos_of_ne_zero hz))))
      (coeff_nonneg ..)).trans ?_
  unfold weight
  exact le_of_eq (by ring)

end BG3
