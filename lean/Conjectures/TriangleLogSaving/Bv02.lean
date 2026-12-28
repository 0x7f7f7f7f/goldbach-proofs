import Conjectures.TriangleLogSaving.Bv02.Lower
import Conjectures.TriangleLogSaving.Bv02.Upper

theorem Conjectures.TriangleLogSaving.Bv02 : (open scoped Classical in
let a := fun n : ℕ => 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)
∀ s : ℕ, 0 < s → ∀ W : ℂ → ℂ, Differentiable ℂ W →
 (∀ z, W (-z) = W z) → (∀ x : ℝ, (W x).im = 0) → 0 < (W 1).re →
 let ok := fun (r : ℝ) (x : Fin s → ℝ) => Monotone x ∧ ∀ i, |x i| ≤ r
 let Y := fun (M n : ℕ) (x : Fin s → ℝ) =>
   ∑ i, let t : ℝ := 1 + x i/(M:ℝ)^2
        (W (t:ℂ)).re * (1 + Real.cos (a n*t))
 ∃ r c C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < C ∧
  ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
   (∀ x y, ok r x → ok r y → ∀ i, ∃ n ∈ Finset.Icc 1 M,
    c*|x i - y i|^s ≤ |Y M n x - Y M n y|) ∧
   (∀ t : ℝ, 0 < t → t ≤ r →
    ∃ x y, ok t x ∧ ok t y ∧ (∃ i, c*t ≤ |x i-y i|) ∧
    ∀ n ∈ Finset.Icc 1 M, |Y M n x - Y M n y| ≤ C*t^s)) := by
  intro a s hs W hw _ _ h1 ok Y
  have form (M n : ℕ) (x : Fin s → ℝ) :
      Y M n x = ∑ i, BV.obs W (BV.step M) (BV.freq M n)
        (Real.cos (BV.a n)) (Real.sin (BV.a n)) (x i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [BV.obs, BV.freq, BV.step, BV.a, a]
    rw [show 1 + x i / (M:ℝ)^2 = 1 + (1 / (M:ℝ)^2) * x i by ring]
    congr 1
    rw [mul_add, mul_one, Real.cos_add, ← mul_assoc _ _ (x i)]
    ring
  obtain ⟨r,c,hr,hr',hc,M₀,hM₀,lo⟩ := BV.lower s hs W hw h1
  obtain ⟨b,C,hb,hC,up⟩ := BV.upper s hs W hw
  refine ⟨r, min c b, C, hr, hr', lt_min hc hb, hC, M₀, hM₀, ?_⟩
  intro M hM
  constructor
  · intro x y hx hy i
    obtain ⟨n,hn,h⟩ := lo M hM x y hx hy i
    refine ⟨n,hn,?_⟩
    rw [form, form]
    exact (mul_le_mul_of_nonneg_right (min_le_left c b) (by positivity)).trans h
  · intro t ht htr
    obtain ⟨x,y,hx,hy,⟨i,hi⟩,hall⟩ := up M (hM₀.trans hM) t ht (htr.trans hr')
    refine ⟨x,y,hx,hy,⟨i,(mul_le_mul_of_nonneg_right (min_le_right c b) ht.le).trans hi⟩,?_⟩
    intro n hn
    rw [form, form]
    exact hall n hn
