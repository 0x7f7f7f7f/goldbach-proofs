import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.InvStep
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Homogeneous
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.DetLift
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.DualExtract

noncomputable section
open scoped Classical Matrix
namespace MCV

variable {c : Cub ℚ} {n h : ℕ} {z : Slots (n+1) → ℚ}

private theorem cubic_step (hc : CubInv c) (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (t : ℚ) : push (1 + t • op ℚ wt i s) c = c := by
  have hf : Inv (a := 3) (b := 0) wt (fun x _ => c x) := hc
  funext x
  have he := congrFun (congrFun (inv_step hf i s hs t) x) (Fin.elim0 : Word 0)
  simpa [act, push, liftMat, Fintype.sum_unique] using he

private theorem split_invariant (hc : CubInv c)
    (hz : ∀ A : Mat ℚ, A.det ≠ 0 → (block (n+1) A).transpose *ᵥ z = A.det ^ h • z) :
    CubInv (splitCov n z c) := by
  apply cubInv_of_step
  intro i s hs t
  have hn : -s = 1 ∨ -s = -1 := by omega
  let A := 1 + t • op ℚ wt i (-s)
  have hd : A.det = 1 := Geo.rootMat_det i hn t
  have he : push A c = c := cubic_step hc i hn t
  have ht : A.transpose = 1 + t • op ℚ wt i s := by
    simp only [A, Geo.rootMat_transpose, neg_neg]
  have hp := split_eq c A (hz A (hd.trans_ne one_ne_zero))
  rwa [hd, one_pow, one_smul, he, ht] at hp

private theorem push_scale (A : Mat ℚ) (u : ℚ) (c : Cub ℚ) :
    push A (u • c) = u • push A c := by
  funext x
  simp only [push, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem split_inverse (A : Mat ℚ) (ha : A.det ≠ 0)
    (hz : (block (n+1) A).transpose *ᵥ z = A.det ^ h • z)
    {u : ℚ} (hu : splitCov n z c = u • c) :
    splitCov n z (push A c) = A.det ^ h • u • push (A⁻¹).transpose c := by
  calc
    _ = push (A⁻¹).transpose (push A.transpose (splitCov n z (push A c))) := by
      rw [← push_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv A
        (isUnit_iff_ne_zero.mpr ha), Matrix.transpose_one, push_one]
    _ = _ := by rw [split_eq c A hz, hu, push_scale, push_scale]

private theorem dual_from_split (hh : 0 < h) (hd : detF ^ h ∈ cubicAlg c)
    (hz : ∀ A : Mat ℚ, A.det ≠ 0 → (block (n+1) A).transpose *ᵥ z = A.det ^ h • z)
    {u : ℚ} (hu : splitCov n z c = u • c) (hne : u ≠ 0) : DualPower c := by
  refine ⟨h+h, by omega, ?_, ?_⟩
  · rw [pow_add]
    exact (cubicAlg c).mul_mem hd hd
  · intro w
    have hm := (cubicAlg c).mul_mem hd ((cubicAlg c).smul_mem (split_mem n z c w) u⁻¹)
    convert hm using 1
    funext A
    change A.det ^ (h+h) * push (A⁻¹).transpose c w =
      A.det ^ h * (u⁻¹ * splitCov n z (push A c) w)
    rw [pow_add]
    by_cases ha : A.det = 0
    · simp [ha, zero_pow hh.ne']
    · rw [split_inverse A ha (hz A ha) hu, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_left_comm u⁻¹, inv_mul_cancel_left₀ hne, mul_assoc]

theorem dual_power (c : Cub ℚ) (hc : CubInv c)
    (hu : ∀ d : Cub ℚ, CubInv d → ∃ u : ℚ, ∀ z, d z = u * c z)
    (hd : DetPower c) : DualPower c := by
  obtain ⟨h, hh, hd⟩ := hd
  obtain ⟨n, v, hv⟩ := det_coeff hh hd
  obtain ⟨z, hzc, hz⟩ := det_lift v hv
  obtain ⟨u, hsplit⟩ := hu _ (split_invariant hc hz)
  have he : splitCov n z c = u • c := funext hsplit
  apply dual_from_split hh hd hz he
  intro hzero
  apply split_nonzero hzc
  rw [he, hzero, zero_smul]

end MCV
