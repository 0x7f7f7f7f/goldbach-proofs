import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MiddleArcs
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BoxAnchor

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SparseOuter in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
The uniform class measure has negligible energy off the small-denominator arcs.
Average along each of the four coordinate lines, with step M. Away from
these arcs one of the four averages has small absolute value, and the
physical costs of all four translations are controlled by the box boundary.
-/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sparse
open Edge Supply Fejer

variable {N M T Q L : ℕ} [NeZero N] {b : ℝ}

private def pointsOn (M L : ℕ) (i : Fin 4) :=
  (range L).image fun j => j • (M • axisVec i)

private lemma axis_length (i : Fin 4) : ‖axisVec i‖ = 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

private lemma points_average [NeZero M] (i : Fin 4) (L : ℕ) (ξ : Freq N)
    (hh : 4 ≤ (L:ℝ) * ‖ξ (reduce N (M • axisVec i))-1‖) :
    averaging (pointsOn M L i) ξ ≤ 1/4 := by
  let z := ξ (reduce N (M • axisVec i))
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hi : Function.Injective (fun j : ℕ => j • (M • axisVec i)) := by
    intro j k he
    have h := congrArg norm he
    simp only [nsmul_norm,axis_length,mul_one] at h
    exact_mod_cast mul_right_cancel₀ hM.ne' h
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ _
  have hp : 0 < ‖z-1‖ := by
    by_contra! h
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) L) h]
  have hL : 0 < L := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hh
  have hb : ‖∑ j ∈ range L, z^j‖ ≤ (1/2:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hp
    rw [← norm_mul,geom_sum_mul]
    have hu := norm_sub_le (z^L) 1
    rw [norm_pow,hz,one_pow,show ‖(1:ℂ)‖ = 1 by simp] at hu
    change 4 ≤ (L:ℝ)*‖z-1‖ at hh
    linarith only [hh,hu]
  rw [averaging,pointsOn,expect_image hi.injOn,expect_eq_sum_div_card,card_range,norm_div,
    Complex.norm_natCast]
  have he (j : ℕ) : ξ (reduce N (j • M • axisVec i)) = z^j := by
    rw [map_nsmul,AddChar.map_nsmul_eq_pow]
  simp only [he]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr hb) 2) ?_
  norm_num

private def axisLength (T : ℕ) (b : ℝ) := ⌈8*(T:ℝ)/(T:ℝ)^b⌉₊

private lemma points_some (hT : 0 < T) (M : ℕ) (b : ℝ) (i : Fin 4) :
    (pointsOn M (axisLength T b) i).Nonempty :=
  (nonempty_range_iff.mpr (Nat.ceil_pos.mpr (by positivity)).ne').image _

private lemma points_common (M L : ℕ) (i : Fin 4) {x : Triple} (hx : x ∈ pointsOn (period M) L i) :
    Residue.res M x = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [map_nsmul,map_nsmul,res_period,smul_zero]

private lemma points_radius (hT : 0 < T) (hM : 16*(M:ℝ) ≤ (T:ℝ)^(b/2))
    (i : Fin 4) {x : Triple} (hx : x ∈ pointsOn M (axisLength T b) i) :
    ‖x‖ ≤ (Supply.pad (b/4) T:ℝ)/2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hs := (Nat.lt_ceil.mp (mem_range.mp hj)).le
  have ht : 0 < (T:ℝ) := by positivity
  rw [nsmul_norm,nsmul_norm,axis_length,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
  rw [Supply.pad]
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num))
  rw [show (1:ℝ)-2*(b/4)=1-b/2 by ring, rpow_sub ht, rpow_one]
  have he : (T:ℝ)^b = (T:ℝ)^(b/2) * (T:ℝ)^(b/2) := by
    rw [← rpow_add ht,add_halves]
  rw [he]
  field_simp
  linarith

private lemma outside_average [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    {ξ : Freq N} (hξ : ¬ major T b Q ξ) :
    ∃ i : Fin 4, averaging (pointsOn M (axisLength T b) i) ξ ≤ 1/4 := by
  have hh : ∃ i, ((T:ℝ)^b/T)/2 < ‖ξ (reduce N (M • axisVec i))-1‖ := by
    by_contra! h
    obtain ⟨ρ,hρ,hn⟩ := approximate_order (NeZero.pos M) hd (power_near h)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hn
    exact hξ ⟨ρ,hρ.trans hQ,hn⟩
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,points_average i _ ξ ?_⟩
  have hL : 8*(T:ℝ)/(T:ℝ)^b ≤ (axisLength T b:ℝ) := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul hL hi.le (by positivity) (by positivity))
  field_simp
  norm_num


private lemma axis_tail [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    (J : Freq N → ℂ) :
    (𝔼 ξ, if major T b Q ξ then (0:ℝ) else ‖J ξ‖^2) ≤
      ∑ i : Fin 4, 2 * Balance.miss (averaging (pointsOn M (axisLength T b) i)) J := by
  simp only [Balance.miss,mul_expect,← expect_sum_comm]
  refine expect_le_expect fun ξ _ => ?_
  split
  · exact sum_nonneg fun _ _ => by positivity
  rename_i hξ
  obtain ⟨i,hi⟩ := outside_average hT hd hQ hξ
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (by nlinarith only [hi,sq_nonneg (1/4 - averaging (pointsOn M (axisLength T b) i) ξ)])

theorem box_tail (M : ℕ) [NeZero M] {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (Q : ℕ) (hQ : period M ≤ Q) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T<N → T.factorial ∣ N →
      ∀ x : Residue.Ring M,
      (𝔼 ξ : Freq N, if major T b Q ξ then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
        δ * share M T := by
  have htend := (tendsto_rpow_atTop (half_pos hb)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hη : 0 < b/4 := by positivity
  filter_upwards [htend.eventually (eventually_ge_atTop (16*(period M:ℝ))),
    pad_relative hη M (show 0 < δ/8 by positivity),eventually_ge_atTop (period M)] with T hM hpad hT
  intro N _ hN hd x
  have hp := period_pos (NeZero.pos M)
  letI : NeZero (period M) := ⟨hp.ne'⟩
  have ht := hp.trans_le hT
  have hv := (Nat.dvd_factorial hp hT).trans hd
  refine (axis_tail ht hv hQ (Edge.wave (N:=N) (bulk M T x))).trans ?_
  have hcost (i : Fin 4) : Balance.miss
      (averaging (N:=N) (pointsOn (period M) (axisLength T b) i)) (Edge.wave (bulk M T x)) ≤
      δ/8 * share M T := by
    refine le_trans (adjust_miss (points_some ht (period M) b i) hN x ht (pad_le hη ht) ?_ ?_) hpad
    · intro v hv w hw
      exact (norm_sub_le v w).trans
        (by linarith only [points_radius ht hM i hv,points_radius ht hM i hw])
    · intro v hv w hw
      rw [points_common _ _ _ hv,points_common _ _ _ hw]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcost i) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring)

end Qrt2.Sparse

end
end
