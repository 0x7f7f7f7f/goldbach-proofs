import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowBase
-- SPDX-License-Identifier: Apache-2.0

/- Short returns of polynomial phases. The support and shift argument in
many_stride adapts OGPLongProof.High.many.diff by Goldbach Proofs
contributors, Apache-2.0. Keeping the auxiliary stride variable lets us
improve the accuracy of each return by the length of the interval. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma near_mul_nat {x e : ℝ} (h : near x e) (q : ℕ) : near (q*x) (q*e) := by
  simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] using h.scale (q:ℤ)

lemma near_add {x y e u : ℝ} (h : near x e) (h' : near y u) : near (x+y) (e+u) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

lemma many_stride {D : ℝ} {A : ℕ} {P : ℕ → Prop} (h : many A D P)
    (hd : 16 ≤ D) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (j : ℕ) (hj : 1 ≤ j) (ha : D^4 * j ≤ A) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ D^4 ∧ many A (D^4) (fun a => P a ∧ P (a+k*j)) := by
  have hD : 0 < D := by linarith
  let K := ⌊D^3⌋₊
  have hk3 : (K : ℝ) ≤ D^3 := Nat.floor_le (by positivity)
  have hk2 : 2*D^2 < K := by
    have ht : D^3 < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have : 1 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have hk0 : 0 < (K:ℝ) := lt_trans (by positivity) hk2
  have hk : 0 < K := by exact_mod_cast hk0
  have hK : 1/(K:ℝ) < (1/D)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_lt_one_div hk0 (by positivity)]
    linarith
  have hK4 := hk3.trans (pow_le_pow_right₀ (show 1 ≤ D by linarith) (by decide : 3 ≤ 4))
  have hs : K*j ≤ A := by exact_mod_cast (mul_le_mul_of_nonneg_right hK4 (Nat.cast_nonneg j)).trans ha
  let S := range (2*A)
  let U : ℕ → ℂ := fun a => if P a then 1 else 0
  have ub (a) : ‖U a‖ ≤ 1 := by unfold U; split <;> simp
  have hT : 1/D ≤ ‖𝔼 i ∈ range K, 𝔼 a ∈ S, (1:ℂ) * U (a+i*j)‖ := by
    have hs' (i) (hi : i ∈ range K) :
        (𝔼 a ∈ S, (1:ℂ) * U (a+i*j)) = 𝔼 a ∈ S, U a := by
      simp only [one_mul]
      exact av_shift_nat ((Nat.mul_le_mul_right j (mem_range.mp hi).le).trans hs)
        U (fun a ha' => by have : ¬ P a := by intro h₁; have := hp a h₁; omega
                           simp [U,this])
    rw [expect_congr rfl hs',expect_const (nonempty_range_iff.mpr hk.ne')]
    let w : ℕ → ℝ := fun a => if P a then 1 else 0
    have hh : (𝔼 a ∈ S, U a) = ((𝔼 a ∈ S, w a) : ℝ) := by
      rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
      simp [w,U]
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    exact h.trans (le_abs_self _)
  obtain ⟨r,s,hrs,hsk,hav⟩ := av_vdc hk hK (S:=S) (fun _ => 1)
    (fun i a => U (a+i*j)) (fun _ _ => by simp) (fun _ _ => ub _) (by positivity) hT
  have h₄ : 1/D^4 ≤ (1/D)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
    have hh : 2 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
  let k := s-r
  have hk' : k ≤ K := by unfold k;omega
  refine ⟨k,by unfold k;omega,(Nat.cast_le.mpr hk').trans hK4,?_⟩
  let Q : ℕ → Prop := fun a => P a ∧ P (a+k*j)
  let F : ℕ → ℝ := fun a => if Q a then 1 else 0
  have hz (a) (ha' : a < A ∨ 2*A ≤ a) : F a = 0 := by
    have : ¬ P a := by intro h₁; have := hp a h₁; omega
    simp [F,Q,this]
  have hFS : 1/D^4 ≤ 𝔼 a ∈ S, F a := by
    rw [← av_shift_nat ((Nat.mul_le_mul_right j (show r ≤ K by omega)).trans hs) F hz]
    refine ((h₄.trans hav).trans (tri S _)).trans (expect_le_expect ?_)
    intro a _
    have he : a+s*j = a+r*j+k*j := by
      rw [add_assoc,← add_mul, show r+k=s by unfold k;omega]
    rw [he]
    by_cases h₁ : P (a+r*j) <;> by_cases h₂ : P (a+r*j+k*j) <;> simp [U,F,Q,h₁,h₂]
  unfold many
  apply hFS.trans
  apply expect_le_expect
  intro a _
  by_cases h₁ : P a <;> by_cases h₂ : P (a+k*j) <;> simp [F,Q,h₁,h₂]

end Conjectures.Goldbach.Maynard11over21.Single
