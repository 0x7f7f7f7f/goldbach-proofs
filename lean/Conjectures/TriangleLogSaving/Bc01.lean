import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Bc01 : (open scoped Classical in
∀ r x y z a b : ℝ, 0 < r → 0 < x → 0 < y → 0 < z → 0 < a → 0 < b →
let T := Fin 4 → ℝ → ℝ → ℝ → ℝ
let F := fun (L : T) (u v w : ℝ) =>
 (L 0 u v w - L 1 u v w + L 2 u v w - L 3 u v w) / r
let ok := fun L : T => ∀ u v w : ℝ,
 (∀ i, 0 ≤ L i u v w) ∧
 (∀ t : ℝ, F L (u+t) v w - F L u v w = t*(v*w-x) ∧
   F L u (v+t) w - F L u v w = t*(u*w-y) ∧
   F L u v (w+t) - F L u v w = t*(u*v-z)) ∧
 (w ≤ 0 → L 0 u v w = 0) ∧ (0 ≤ w → L 3 u v w = 0) ∧
 (a ≤ u → b ≤ v → L 2 u v w = 0 ∧ L 3 u v w = 0) ∧
 (u ≤ -a → v ≤ -b → L 0 u v w = 0 ∧ L 1 u v w = 0)
(∀ L : T, ok L → |F L 0 0 0| ≤ a*x+b*y ∧
    F L 0 0 0 = a*x+b*y-L 1 a b 0/r) ∧
(z ≤ a*b → ∀ c : ℝ, |c| ≤ a*x+b*y → ∃ L : T, ok L ∧ F L 0 0 0 = c)) := by
  classical
  intro r x y z a b hr hx hy hz ha hb T F ok
  constructor
  · intro L hL
    have e (u v : ℝ) : F L u v 0 = F L 0 0 0 - u*x - v*y := by
      have h₁ := ((hL 0 0 0).2.1 u).1
      have h₂ := ((hL u 0 0).2.1 v).2.1
      simp only [zero_add] at h₁ h₂
      linarith
    have e₁ := e a b
    have e₂ := e (-a) (-b)
    have high : F L a b 0 = -L 1 a b 0 / r := by
      obtain ⟨_, _, h₀, _, h, _⟩ := hL a b 0
      obtain ⟨h₂,h₃⟩ := h le_rfl le_rfl
      simp [F, h₀ le_rfl, h₂, h₃]
    have low : F L (-a) (-b) 0 = L 2 (-a) (-b) 0 / r := by
      obtain ⟨_, _, _, h₃, _, h⟩ := hL (-a) (-b) 0
      obtain ⟨h₀,h₁⟩ := h le_rfl le_rfl
      simp [F, h₀, h₁, h₃ le_rfl]
    rw [neg_div] at high
    have hi := div_nonneg ((hL a b 0).1 1) hr.le
    have lo := div_nonneg ((hL (-a) (-b) 0).1 2) hr.le
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · intro hba c hc
    let g := fun u v w : ℝ => u * v * w - u * x - v * y - w * z + c
    let P := fun u v w => r * max (g u v w) 0
    let N := fun u v w => r * max (-g u v w) 0
    let L : T := fun i u v w =>
      if a ≤ u ∧ b ≤ v then ![P u v w, N u v w, 0, 0] i
      else if u ≤ -a ∧ v ≤ -b then ![0, 0, P u v w, N u v w] i
      else ![0, N u v w, P u v w, 0] i
    have bal (u v w : ℝ) : (P u v w - N u v w) / r = g u v w := by
      dsimp [P,N]
      rw [← mul_sub, mul_div_cancel_left₀ _ hr.ne']
      rcases le_total (g u v w) 0 with h|h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    have eq (u v w : ℝ) : F L u v w = g u v w := by
      dsimp only [F,L]
      split_ifs <;> simp <;> convert bal u v w using 1 <;> ring
    refine ⟨L, ?_, by rw [eq]; simp [g]⟩
    intro u v w
    have hp : 0 ≤ P u v w := mul_nonneg hr.le (le_max_right _ _)
    have hn : 0 ≤ N u v w := mul_nonneg hr.le (le_max_right _ _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [L]
      split_ifs <;> fin_cases i <;> simp [hp, hn]
    · intro t
      simp only [eq]
      dsimp only [g]
      constructor
      · ring
      constructor <;> ring
    · intro hw
      by_cases H : a ≤ u ∧ b ≤ v
      · have huv := hba.trans (mul_le_mul H.1 H.2 hb.le (ha.le.trans H.1))
        have hg : g u v w ≤ 0 := by
          dsimp only [g]
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hw,
            mul_le_mul_of_nonneg_right H.1 hx.le, mul_le_mul_of_nonneg_right H.2 hy.le,
            (abs_le.mp hc).2]
        simp [L, H, P, max_eq_right hg]
      · simp [L, H]
    · intro hw
      by_cases H : u ≤ -a ∧ v ≤ -b
      · have huv : z ≤ u*v := by
          have h1 : a ≤ -u := by linarith [H.1]
          have h2 : b ≤ -v := by linarith [H.2]
          simpa using hba.trans (mul_le_mul h1 h2 hb.le (ha.le.trans h1))
        have hg : 0 ≤ g u v w := by
          dsimp only [g]
          linarith [mul_nonneg (sub_nonneg.mpr huv) hw,
            mul_le_mul_of_nonneg_right H.1 hx.le, mul_le_mul_of_nonneg_right H.2 hy.le,
            (abs_le.mp hc).1]
        simp [L, H, N, max_eq_right (neg_nonpos.mpr hg)]
      · simp [L, H]
    · intro hu hv
      simp [L, hu, hv]
    · intro hu hv
      have h : ¬a ≤ u := by linarith
      simp [L, h, hu, hv]
