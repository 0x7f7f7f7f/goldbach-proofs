import Mathlib

theorem Conjectures.TriangleLogSaving.Hy05 : (open scoped Classical in
∀ z : ℝ, (z = 0 ∨ ∃ h : ℕ, z = (1/2:ℝ)^h) →
  let φ := fun j : ℕ => z^j * ((1-z)^2 - z^2/2^(j+1))
  let I : ℝ := if z = 1 then 1 else 0
  240111890617/831446637525 - (48099667384/166289327505) * φ 0 - (152245234112/277148879175) * φ 1 - (184442328064/118778091075) * φ 2 + (1967519399936/831446637525) * φ 3 - (10191506505728/831446637525) * φ 4 ≤ I ∧
  I ≤ 3244651082/11235404565 - (3244651082/11235404565) * φ 0 - (2109464872/3745134855) * φ 1 - (69207488/48638115) * φ 2 + (21583737856/11235404565) * φ 3 - (18911756288/1605057795) * φ 4) := by
  intro z hz φ I
  have small : z = 1 ∨ z = 1/2 ∨ z = 1/4 ∨ z = 1/8 ∨ z = 1/16 ∨ (0 ≤ z ∧ z ≤ 1/32) := by
    rcases hz with rfl | ⟨n, rfl⟩
    · norm_num
    by_cases hn : 5 ≤ n
    · right; right; right; right; right
      refine ⟨by positivity, ?_⟩
      exact (pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num) hn).trans (by norm_num)
    · have cs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases cs with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rcases small with rfl | rfl | rfl | rfl | rfl | ⟨h0,hz'⟩
  · norm_num [φ, I]
  · norm_num [φ, I]
  · norm_num [φ, I]
  · norm_num [φ, I]
  · norm_num [φ, I]
  have hi : I = 0 := if_neg (by linarith)
  rw [hi]
  have h2 : 0 ≤ 1 - 2*z := by linarith
  have h4 : 0 ≤ 1 - 4*z := by linarith
  have h8 : 0 ≤ 1 - 8*z := by linarith
  have h16 : 0 ≤ 1 - 16*z := by linarith
  have h32 : 0 ≤ 1 - 32*z := by linarith
  have ha : 0 ≤ 386446303 - 301300718*z := by linarith
  have hb : 0 ≤ 160907548 - 125239597*z := by linarith
  constructor
  · apply sub_nonneg.mp
    have h : 0 ≤ (1-2*z)*(1-4*z)*(1-8*z)*(1-16*z)*(1-32*z)*
        (386446303-301300718*z)/831446637525 := by positivity
    convert h using 1
    dsimp only [φ]
    ring
  · have h : 0 ≤ z*(1-2*z)*(1-4*z)*(1-8*z)*(1-16*z)*
        (160907548-125239597*z)/11235404565 := by positivity
    convert h using 1
    dsimp only [φ]
    ring
