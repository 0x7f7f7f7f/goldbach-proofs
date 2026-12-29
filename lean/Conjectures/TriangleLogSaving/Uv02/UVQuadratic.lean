import Mathlib
import Conjectures.TriangleLogSaving.Bv01

/-!
Quadratic phases with a separated linear term.

We use the public chord estimates and the complementary quadratic bound
from itskashira's BV01 solution. The argument below works directly with a
lower bound for the distance to every integer, so there is no choice of
a nearest residue to propagate through later estimates.
-/

noncomputable section
namespace UVQuadratic

open Finset
open BvUpper (e e_add e_norm e_up e_low rho)

def F (M : ℕ) (δ γ : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 M, e (δ * (n:ℝ)^2 + γ * n)

def phase (δ γ : ℝ) (j : ℕ) : ℝ := γ + (2 * (j:ℝ) + 1) * δ

def den (δ γ : ℝ) (j : ℕ) : ℂ := 1 - e (phase δ γ j)

theorem den_bound {M : ℕ} (hM : 0 < M) {δ γ D : ℝ}
    (h : 4 * M * |δ| ≤ D) (sep : ∀ k : ℤ, D ≤ |γ - k|)
    {j : ℕ} (hj : j ≤ M) : D ≤ ‖den δ γ j‖ := by
  rw [den, norm_sub_rev]
  refine le_trans ?_ (e_low _)
  let x := phase δ γ j
  let a := ⌊x+1/2⌋
  have ht : D ≤ |rho x| + (2 * (j:ℝ) + 1) * |δ| := by
    refine (sep a).trans ?_
    have eq : γ - (a:ℝ) = rho x - ((2 * (j:ℝ) + 1) * δ) := by
      unfold rho
      change γ - (a:ℝ) = x - (a:ℝ) - _
      unfold x phase
      ring
    rw [eq]
    exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (j:ℝ) + 1)])
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h₂ : (j:ℝ) ≤ M := by exact_mod_cast hj
  change D ≤ 4 * |rho x|
  linarith [mul_le_mul_of_nonneg_right (show 2 * (j:ℝ) + 1 ≤ 3 * M by linarith) (abs_nonneg δ)]

theorem den_diff (δ γ : ℝ) (j : ℕ) :
    ‖den δ γ (j+1) - den δ γ j‖ ≤ 16 * |δ| := by
  have hp : phase δ γ (j+1) = phase δ γ j + 2 * δ := by
    unfold phase
    push_cast
    ring
  rw [den, den, hp, e_add, sub_sub_sub_cancel_left, norm_sub_rev,
    ← mul_sub_one, norm_mul, e_norm, one_mul]
  exact (e_up _).trans_eq (by rw [abs_mul, Nat.abs_ofNat]; ring)

/-- A phase increments estimate with explicit control of the total error.
Use consecutive outgoing ratios so that both endpoints cost just one inverse. -/
theorem variation (M : ℕ) (z u : ℕ → ℂ) (D V : ℝ)
    (hd : 0 < D) (hv : 0 ≤ V) (hz : ∀ j, ‖z j‖ = 1)
    (hr : ∀ j, z (j+1) = z j * (1-u (j+1)))
    (hu : ∀ j ≤ M, D ≤ ‖u j‖)
    (hdiff : ∀ j, ‖u (j+1) - u j‖ ≤ V) :
    ‖∑ j ∈ range M, z j‖ ≤ 2 / D + M * (V / D^2) := by
  let f j := z j * (u j)⁻¹
  have nz (j) (hj : j ≤ M) : u j ≠ 0 := norm_pos_iff.mp (hd.trans_le (hu j hj))
  have hf (j) (hj : j ≤ M) : ‖f j‖ ≤ 1 / D := by
    unfold f
    rw [norm_mul, hz, one_mul, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hd (hu j hj)
  have eq (j : ℕ) (hj : j ∈ range M) :
      z j = (f j - f (j+1)) + z j * ((u (j+1))⁻¹ - (u j)⁻¹) := by
    have ne := nz (j+1) (mem_range.mp hj)
    unfold f
    rw [hr j]
    have cancel := mul_inv_cancel₀ ne
    linear_combination -(z j) * cancel
  rw [sum_congr rfl eq, sum_add_distrib, sum_range_sub']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans ((add_le_add (hf 0 (by omega)) (hf M le_rfl)).trans_eq (by ring))
  · refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => V / D^2) fun j hj => ?_).trans_eq (by simp)
    have lt := mem_range.mp hj
    rw [norm_mul, hz, one_mul, inv_sub_inv (nz _ lt) (nz _ lt.le),
      norm_div, norm_mul, norm_sub_rev]
    refine div_le_div₀ hv (hdiff j) (by positivity) ?_
    rw [sq]
    exact mul_le_mul (hu _ lt) (hu _ lt.le) hd.le (norm_nonneg _)

theorem F_range (M : ℕ) (δ γ : ℝ) :
    F M δ γ = ∑ j ∈ range M, e (δ * (j+1:ℝ)^2 + γ * (j+1)) := by
  have ic : Icc 1 M = Ico 1 (M+1) := by ext; simp
  rw [F, ic, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [add_comm (1:ℝ)]

theorem linear_bound {M : ℕ} {δ γ D : ℝ} (hd : 0 < D)
    (h : 4 * M * |δ| ≤ D) (sep : ∀ k : ℤ, D ≤ |γ - k|) :
    ‖F M δ γ‖ ≤ 6 / D := by
  rcases M.eq_zero_or_pos with hM|hM
  · rw [hM, F_range, range_zero, sum_empty, norm_zero]
    positivity
  let z (j : ℕ) := e (δ * (j+1:ℝ)^2 + γ * (j+1))
  have hr (j : ℕ) : z (j+1) = z j * (1 - den δ γ (j+1)) := by
    unfold den z
    rw [sub_sub_cancel, ← e_add]
    congr 1
    unfold phase
    push_cast
    ring
  rw [F_range]
  refine (variation M z (den δ γ) D (16*|δ|) hd (by positivity)
    (fun _ => e_norm _) hr (fun _ j => den_bound hM h sep j) (den_diff δ γ)).trans ?_
  field_simp
  linarith

theorem F_zero_bound (M : ℕ) (δ γ : ℝ) : ‖F M δ γ‖ ≤ M := by
  unfold F
  refine (norm_sum_le _ _).trans ?_
  simp [e_norm, Nat.card_Icc]

theorem F_shift (M : ℕ) (δ γ : ℝ) :
    F M δ γ = e (δ+γ) * ∑ j ∈ range M, e (δ * (j:ℝ)^2 + (γ+2*δ) * j) := by
  rw [F_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← e_add]
  congr 1
  ring

theorem quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (δ γ : ℝ), δ ≠ 0 → |δ| * M ≤ 1 →
      ‖F M δ γ‖ ≤ C / Real.sqrt |δ| := by
  obtain ⟨C, hc, h⟩ := BvShort.bound
  refine ⟨C, hc, ?_⟩
  intro M δ γ hd hm
  rw [F_shift, norm_mul, e_norm, one_mul]
  exact h δ (γ+2*δ) M hd hm

/-- Convenient conversion for the 2πi convention on the original problem. -/
theorem e_eq (t : ℝ) : e t = Complex.exp (2 * (Real.pi:ℂ) * Complex.I * t) := by
  unfold e
  congr 1
  push_cast
  ring

theorem repr (M : ℕ) (δ γ : ℝ) :
    F M δ γ = ∑ n ∈ Icc 1 M,
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (δ * (n:ℝ)^2 + γ * n : ℝ)) := by
  simp only [F, e_eq]

/-- A nonzero Fourier mode remains away from the integers under any
translation by at most half the mesh. -/
theorem grid_sep {q s : ℕ} (hs : 0 < s) (hsq : s < q) {γ : ℝ}
    (hγ : 2 * q * |γ| ≤ 1) (k : ℤ) :
    (min (s:ℝ) ((q:ℝ)-s)) / (2 * q) ≤ |γ - (s:ℝ)/q - k| := by
  have hq : (0:ℝ) < q := by exact_mod_cast hs.trans hsq
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (s:ℝ)+1 ≤ q := by exact_mod_cast hsq
  have eq : (γ - (s:ℝ)/q - k) * (2 * (q:ℝ)) = 2*q*γ - 2*s - 2*q*k := by
    field_simp
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*q), ← abs_of_pos (by positivity : (0:ℝ) < 2*q),
    ← abs_mul, eq]
  rcases le_or_gt 0 k with hk|hk
  · apply (min_le_left _ _).trans
    apply le_trans _ (neg_le_abs _)
    have hp : (0:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self γ) (by positivity : 0 ≤ 2*(q:ℝ))]
  · apply (min_le_right _ _).trans
    apply le_trans _ (le_abs_self _)
    have hp : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs γ) (by positivity : 0 ≤ 2*(q:ℝ))]

theorem mode_bound {M q s : ℕ} (hs : 0 < s) (hsq : s < q) {δ γ : ℝ}
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1) :
    ‖F M δ (γ - (s:ℝ)/q)‖ ≤ 12 * q * (1/(s:ℝ) + 1/((q:ℝ)-s)) := by
  have q0 : 0 < q := hs.trans hsq
  have sq : (s:ℝ) < q := by exact_mod_cast hsq
  have lo : (1:ℝ) ≤ min (s:ℝ) ((q:ℝ)-s) :=
    le_min (by exact_mod_cast hs) (le_sub_iff_add_le.mpr (by norm_cast; omega))
  have sq0 : 0 < (q:ℝ)-s := sub_pos.mpr sq
  have h₀ : 0 < min (s:ℝ) ((q:ℝ)-s) := lt_of_lt_of_le zero_lt_one lo
  refine (linear_bound ?_ ?_ (grid_sep hs hsq hγ)).trans ?_
  · positivity
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * q)]
    exact (show 4 * (M:ℝ) * |δ| * (2 * q) ≤ 1 by linarith).trans lo
  · rw [mul_add, div_div_eq_mul_div]
    rcases min_choice (s:ℝ) ((q:ℝ)-s) with h|h
    · rw [h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_of_eq (by ring)
    · rw [h]
      apply le_add_of_nonneg_of_le (by positivity)
      exact le_of_eq (by ring)

theorem grid_harmonic (q : ℕ) :
    ∑ j ∈ (range q).erase 0, (1/(j:ℝ) + 1/((q:ℝ)-j)) ≤ 2 * (1 + Real.log q) := by
  have seteq : (range q).erase 0 = Ico 1 q := by
    ext; simp only [mem_erase, mem_range, mem_Ico]; omega
  have ref : ∑ j ∈ Ico 1 q, 1/((q:ℝ)-j) = ∑ j ∈ Ico 1 q, 1/(j:ℝ) := by
    calc
      _ = ∑ j ∈ Ico 1 q, 1/((q-j:ℕ):ℝ) :=
        sum_congr rfl fun j h => by rw [Nat.cast_sub (mem_Ico.mp h).2.le]
      _ = _ := by
        simpa using sum_Ico_reflect (fun n => 1/(n:ℝ)) 1 (m := q) (n := q) (by omega)
  rw [seteq, sum_add_distrib, ref, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (b := ∑ j ∈ Ico 1 (q+1), 1/(j:ℝ)) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => by simp only [mem_Ico] at *; omega) (by intros; positivity)
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simpa [harmonic, add_comm (1:ℝ)] using harmonic_le_one_add_log q

/-- With Dirichlet order 8M a single nearest mode suffices, uniformly
even for small q, with no short list of exceptional neighbours. -/
theorem error_bound {M q : ℕ} (hq : 0 < q) {δ γ : ℝ}
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1)
    (G : ℕ → ℂ) (hG : ∀ i, ‖G i‖ ≤ 2 * Real.sqrt q) :
    ‖(1 / (q:ℂ)) * ∑ s ∈ (range q).erase 0, G s * F M δ (γ - (s:ℝ)/q)‖ ≤
      48 * Real.sqrt q * (1 + Real.log q) := by
  let K := 2 * Real.sqrt q * (12*q)
  have k0 : 0 ≤ K := by unfold K; positivity
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    _ ≤ 1/(q:ℝ) * ∑ s ∈ (range q).erase 0,
        K * (1/(s:ℝ) + 1/((q:ℝ)-s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      obtain ⟨ne,h⟩ := mem_erase.mp hs
      rw [norm_mul, show K = 2 * Real.sqrt q * (12*q) from rfl, mul_assoc (2 * Real.sqrt q)]
      exact mul_le_mul (hG s) (mode_bound (Nat.pos_of_ne_zero ne) (mem_range.mp h) hδ hγ)
        (norm_nonneg _) (by positivity)
    _ ≤ 1/(q:ℝ) * (K * (2 * (1 + Real.log q))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (grid_harmonic q) k0) (by positivity)
    _ = _ := by
      unfold K
      field_simp
      ring

end UVQuadratic
end
