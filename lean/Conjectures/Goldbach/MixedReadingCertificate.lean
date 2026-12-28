import Mathlib.Tactic

section
namespace DigitSieve
noncomputable section

def mixedWords (a b c x z : ℝ) : ℕ → ℝ → ℝ
  | 0, u => (c+u)^2
  | n+1, u => x*(mixedWords a b c x z n (u+a) +
      z*(b+u)^2*mixedWords a b c x z n 0)

abbrev MixedState := ℝ × ℝ × ℝ

def mixedValue (y : MixedState) (u : ℝ) : ℝ :=
  y.1 + 2*u*y.2.1 + u^2*y.2.2

def mixedStep (a b x z : ℝ) (y : MixedState) : MixedState :=
  (x*((1+z*b^2)*y.1 + 2*a*y.2.1 + a^2*y.2.2),
   x*(z*b*y.1 + y.2.1 + a*y.2.2),
   x*(z*y.1 + y.2.2))

theorem mixed_words_exact (a b c x z : ℝ) (n : ℕ) (u : ℝ) :
    mixedWords a b c x z n u =
    mixedValue ((mixedStep a b x z)^[n] (c^2, c, 1)) u := by
  induction n generalizing u with
  | zero =>
    simp only [mixedWords, Function.iterate_zero_apply, mixedValue]
    ring
  | succ n ih =>
    rw [mixedWords, ih, ih, Function.iterate_succ_apply']
    unfold mixedValue mixedStep
    ring

theorem mixed_step_mono {a b x z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hz : 0 ≤ z) : Monotone (mixedStep a b x z) := by
  intro y w h
  have h₀ := h.1
  have h₁ := h.2.1
  have h₂ := h.2.2
  unfold mixedStep
  refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> gcongr

theorem mixed_majorant (a b x z t scale h j k : ℝ)
    (hk : 0 ≤ k) (he : x*z*scale ≤ t)
    (h₀ : scale = x*(scale + 2*a*h + a^2*j) + t*b^2)
    (h₁ : h = x*(h + a*j) + t*b)
    (h₂ : j = x*j + t) (hb : 0 ≤ b) :
    mixedStep a b x z (k*scale, k*h, k*j) ≤ (k*scale, k*h, k*j) := by
  have hu := mul_le_mul_of_nonneg_right he (sq_nonneg b)
  have hv := mul_le_mul_of_nonneg_right he hb
  unfold mixedStep
  refine ⟨?_, ?_, ?_⟩ <;> dsimp
  · linear_combination -k*h₀ + k*hu
  · linear_combination -k*h₁ + k*hv
  · linear_combination -k*h₂ + k*he

theorem mixed_all_lengths {a b c x z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (L : ℕ) (w : MixedState)
    (hp : ∀ i < L, mixedWords a b c x z i 0 ≤ w.1)
    (hs : (mixedStep a b x z)^[L] (c^2, c, 1) ≤ w)
    (hw : mixedStep a b x z w ≤ w) (n : ℕ) :
    mixedWords a b c x z n 0 ≤ w.1 := by
  by_cases h : n < L
  · exact hp n h
  have htail : ∀ i, L ≤ i → (mixedStep a b x z)^[i] (c^2, c, 1) ≤ w := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hs
    | succ i _ ih =>
      rw [Function.iterate_succ_apply']
      exact (mixed_step_mono ha hb hx hz ih).trans hw
  rw [mixed_words_exact]
  simpa [mixedValue] using (htail n (le_of_not_gt h)).1

theorem mixed_skip (f : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ i, x*f i ≤ f (i+1)) (n d : ℕ) :
    x^d * f n ≤ f (n+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih hx).trans (h (n+d))

theorem mixed_midpoint (c s x M f g : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : 0 ≤ s) (hu : c^2+s^2 = 1) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hs' : s ≤ 2*x) (hv : 1+x/2 ≤ c+s) (hM : 415/1000 ≤ M)
    (hf : f ≤ M + 3/25*(1-x)) (hg : g ≤ M + 3/25*x) :
    s*(1+s*f)+c*(1+c*g) ≤ (1+M)*(c+s) ∧
    (1+s*f)+(1+c*g) ≤ (2+M)*(c+s) := by
  have hx₀ : 0 ≤ 1-2*x := by linarith only [hx']
  have hs₂ : s^2 ≤ 4*x^2 := by nlinarith only [hs, hs', hx]
  have hs₃ : s^2*(1-2*x) ≤ x/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs₂ hx₀, mul_nonneg hx (sq_nonneg (4*x-1))]
  have hMx : 0 ≤ M := by linarith only [hM]
  have hev : M + (3/25)*(x+x/2) ≤ M*(c+s) := by
    nlinarith only [mul_le_mul_of_nonneg_left hv hMx, mul_le_mul_of_nonneg_right hM hx, hx]
  constructor
  · have hw : s^2*(1-x)+c^2*x ≤ x+x/2 := by
      linear_combination hs₃ + x*hu
    linear_combination s^2*hf + c^2*hg + (3/25)*hw + M*hu + hev
  · have hw : s*(1-x)+c*x ≤ 3*x := by
      nlinarith only [hs', mul_nonneg hs hx, mul_le_mul_of_nonneg_right hc' hx]
    have hg' := mul_le_mul_of_nonneg_left hg hc
    have hf' := mul_le_mul_of_nonneg_left hf hs
    linarith only [hg', hf', hw, hv, hx]

end
end DigitSieve
end

theorem Conjectures.Goldbach.MixedReadingCertificate :
  (by
  classical
  exact ∀ (a b c x z : ℝ) (G : ℕ → ℝ → ℝ),
    (∀ u, G 0 u = (c+u)^2) →
    (∀ n u, G (n+1) u = x*(G n (u+a) + z*(b+u)^2*G n 0)) →
    let T := fun y : ℝ × ℝ × ℝ =>
      (x*((1+z*b^2)*y.1 + 2*a*y.2.1 + a^2*y.2.2),
       x*(z*b*y.1 + y.2.1 + a*y.2.2), x*(z*y.1 + y.2.2))
    let v := (c^2, c, (1 : ℝ))
    (∀ (n : ℕ) (u : ℝ), let y := T^[n] v
      G n u = y.1 + 2*u*y.2.1 + u^2*y.2.2) ∧
    (0 ≤ a → 0 ≤ b → 0 ≤ x → 0 ≤ z → ∀ (L : ℕ) (w : ℝ × ℝ × ℝ),
      (∀ i < L, G i 0 ≤ w.1) → T^[L] v ≤ w → T w ≤ w → ∀ n, G n 0 ≤ w.1)) := by
  classical
  intro a b c x z G h0 h1 T v
  have he : G = DigitSieve.mixedWords a b c x z := by
    funext n u
    induction n generalizing u with
    | zero => rw [h0, DigitSieve.mixedWords]
    | succ n ih => rw [h1,DigitSieve.mixedWords,ih,ih]
  subst G
  refine ⟨DigitSieve.mixed_words_exact a b c x z, ?_⟩
  intro ha hb hx hz L w hp hs hw
  exact DigitSieve.mixed_all_lengths (c:=c) ha hb hx hz L w hp hs hw
