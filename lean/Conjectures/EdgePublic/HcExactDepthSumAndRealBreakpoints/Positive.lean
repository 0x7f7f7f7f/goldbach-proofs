import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

open Filter Topology

private theorem floor_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℝ => N⁻¹ * (⌊N*x⌋₊ : ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun N : ℝ => x - N⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x) (f := atTop (α := ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have h' := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N*x)).le
      (inv_nonneg.mpr hN.le)
    rw [inv_mul_cancel_left₀ hN.ne', mul_add, mul_one] at h'
    exact sub_le_iff_le_add.mpr h'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have h' := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hN.le hx))
      (inv_nonneg.mpr hN.le)
    rwa [inv_mul_cancel_left₀ hN.ne'] at h'

private theorem lower_real (a D : ℕ) (hD : 0 < D) (w : ℤ) (z C : ℝ)
    (hw : (((a-1)/D : ℕ) : ℤ) ≤ w) (hz : |(w : ℝ) - z| ≤ C) :
    (a : ℝ) ≤ D * z + (D * (C+1) + 1) := by
  have ha : a ≤ D * ((a-1)/D + 1) + 1 := by
    have := Nat.lt_mul_div_succ (a-1) hD
    omega
  have hw' : (((a-1)/D : ℕ) : ℝ) ≤ w := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hw
  have hq : (((a-1)/D : ℕ) : ℝ) + 1 ≤ z + (C+1) := by
    linarith only [hw', (abs_le.mp hz).2]
  calc
    (a : ℝ) ≤ D * ((((a-1)/D : ℕ) : ℝ) + 1) + 1 := by exact_mod_cast ha
    _ ≤ D * (z + (C+1)) + 1 := by gcongr
    _ = _ := by ring

theorem approxPos (r p K : ℕ) (hp : 2 ≤ p) (e : Fin r → ℕ)
    (m : (Fin r → ℕ) → ℤ) (W : (Fin r → ℕ) → ℤ) :
    let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
    let H := fun x : Fin r → ℝ =>
      let S := Finset.univ.image (B x)
      ∑ t ∈ S, (t - ((insert 0 (S.filter (fun s => s < t))).max'
        (by exact ⟨0, Finset.mem_insert_self _ _⟩))) *
        (m (fun i => (Finset.univ.filter (fun a : Fin K => t ≤ B x (i,a))).card) : ℝ)
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    (∀ n i, (((n i - 1) / p^(e i) : Nat) : Int) ≤ W n) →
    ContinuousOn H Q →
    (∀ x ∈ Q, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin r → Nat, |(W n : ℝ) - H (fun i => (n i : ℝ))| ≤ C) →
    (∀ x ∈ Q, x ≠ 0 → 0 < H x) := by
  intro B H Q hW hc hh ha x hx hx0
  obtain ⟨C, _, hC⟩ := ha
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  have hp' : 0 < p := by omega
  let D := p ^ e i
  have hD : 0 < D := pow_pos hp' _
  let n := fun (N : ℝ) (j : Fin r) => ⌊N * x j⌋₊
  let y := fun (N : ℝ) (j : Fin r) => N⁻¹ * (n N j : ℝ)
  have hy : Tendsto y atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j => floor_limit (x j) (hx j)
  have hyQ : Tendsto y atTop (𝓝[Q] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    intro j
    exact mul_nonneg (inv_nonneg.mpr hN.le) (Nat.cast_nonneg _)
  have hH : Tendsto (fun N => H (y N)) atTop (𝓝 (H x)) := (hc x hx).tendsto.comp hyQ
  let E : ℝ := D * (C+1) + 1
  have ht : Tendsto (fun N : ℝ => D * H (y N) + N⁻¹ * E) atTop (𝓝 (D * H x)) := by
    simpa using (hH.const_mul (D : ℝ)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const E)
  have hle : x i ≤ D * H x := by
    refine le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hy i) ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have hq : (fun j => (n N j : ℝ)) ∈ Q := fun _ => Nat.cast_nonneg _
    have hEq : H (y N) = N⁻¹ * H (fun j => (n N j : ℝ)) :=
      hh _ hq _ (inv_nonneg.mpr hN.le)
    rw [hEq]
    have hb := lower_real (n N i) D hD (W (n N)) _ C (hW (n N) i) (hC (n N))
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN.le)).trans_eq
      (by unfold E; ring)
  exact pos_of_mul_pos_right ((lt_of_le_of_ne (hx i) (Ne.symm hi)).trans_le hle)
    (Nat.cast_nonneg D)

end Depth
