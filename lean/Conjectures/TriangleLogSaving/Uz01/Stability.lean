import Mathlib

namespace UzPick
open Finset Filter Topology Matrix Real
noncomputable section

private lemma dual_product {r : ℕ} {x : Fin (r+1) → ℝ}
    {Y : Matrix (Fin (r+1)) (Fin (r+1)) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, |x i| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (j : Fin (r+1)) :
    |(x ᵥ* Y) j| ≤ ((r:ℝ)+1) * a * b := by
  calc
    |(x ᵥ* Y) j| ≤ ∑ i, |x i * Y i j| := abs_sum_le_sum_abs (fun i => x i * Y i j) univ
    _ ≤ ∑ _i : Fin (r+1), a*b := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hx i) (hY i j) (abs_nonneg _) ha
    _ = ((r:ℝ)+1) * a * b := by simp [mul_assoc]

private lemma controlled_inverse {r : ℕ}
    (A : ℕ → Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hM : M.det ≠ 0)
    (ht : ∀ i j, Tendsto (fun N => A N i j) atTop (𝓝 (M i j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      IsUnit (A N).det ∧ ∀ i j, |(A N)⁻¹ i j| ≤ B := by
  have ht' : Tendsto A atTop (𝓝 M) := by
    change Tendsto (fun N i j => A N i j) atTop (𝓝 (fun i j => M i j))
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j
  have hdet : Tendsto (fun N => (A N).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp ht'
  have hcont : ContinuousAt Ring.inverse M.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hM
  have hi : Tendsto (fun N => (A N)⁻¹) atTop (𝓝 M⁻¹) :=
    (continuousAt_matrix_inv M hcont).tendsto.comp ht'
  let B := (∑ i, ∑ j, |M⁻¹ i j|) + 1
  have hB : 0 < B := by unfold B; positivity
  have hb : ∀ᶠ N : ℕ in atTop, ∀ i j, |(A N)⁻¹ i j| ≤ B := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have hh : Tendsto (fun N => (A N)⁻¹ i j) atTop (𝓝 (M⁻¹ i j)) :=
      ((continuous_id.matrix_elem i j).tendsto M⁻¹).comp hi
    have h₁ : |M⁻¹ i j| ≤ ∑ t, |M⁻¹ i t| :=
      single_le_sum (f := fun t => |M⁻¹ i t|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h₂ : (∑ t, |M⁻¹ i t|) ≤ ∑ s, ∑ t, |M⁻¹ s t| :=
      single_le_sum (f := fun s => ∑ t, |M⁻¹ s t|) (fun _ _ => by positivity) (mem_univ i)
    exact (hh.abs.eventually_lt_const (show |M⁻¹ i j| < B by unfold B; linarith)).mono
      (fun _ h => h.le)
  refine ⟨B,hB,?_⟩
  filter_upwards [hdet.eventually_ne hM, hb] with N hn hh
  exact ⟨isUnit_iff_ne_zero.mpr hn, hh⟩

theorem stable (r : ℕ) (T D : ℕ → Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hM : M.det ≠ 0)
    (ht : ∀ i j, Tendsto (fun N => (D N * T N) i j) atTop (𝓝 (M i j)))
    (C : ℝ) (hC : 0 < C)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ i j, |D N i j| ≤ C * (Real.log N)^r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ v : Fin (r+1) → ℝ,
      (∀ j, |∑ i, v i * T N i j| ≤ C * N) → ∀ i, |v i| ≤ K * N * (Real.log N)^r := by
  obtain ⟨B,hB,hA⟩ := controlled_inverse (fun N => D N * T N) M hM ht
  refine ⟨((r:ℝ)+1)^2*C^2*B, by positivity, ?_⟩
  filter_upwards [hd, hA] with N hD hn
  intro v hv i
  let A := D N * T N
  have hright : T N * (A⁻¹ * D N) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc]
    exact A.nonsing_inv_mul hn.1
  have he : (v ᵥ* T N) ᵥ* A⁻¹ ᵥ* D N = v := by
    rw [vecMul_vecMul, vecMul_vecMul, hright, vecMul_one]
  have hrow : ∀ j, |(v ᵥ* T N) j| ≤ C * N := hv
  have hi := dual_product (by positivity) hrow hn.2
  have hb := dual_product (by positivity) hi hD i
  rw [he] at hb
  exact hb.trans_eq (by ring)

end
end UzPick
