import Mathlib
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {W : Type} [Group W]

theorem inertiaGenerates (d : W →* Multiplicative ℤ) (w : W)
    (hw : (d w).toAdd = 1) :
    Subgroup.closure (insert w (d.ker : Set W)) = ⊤ := by
  apply top_unique
  intro x _
  let n := (d x).toAdd
  have hd : d (w ^ n) = d x := by
    rw [map_zpow]
    apply Multiplicative.toAdd.injective
    simp [hw,n]
  have h : (w ^ n)⁻¹ * x ∈ d.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hd, inv_mul_cancel]
  let S := Subgroup.closure (insert w (d.ker : Set W))
  have hs : w ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
  have ht : (w ^ n)⁻¹ * x ∈ S := Subgroup.subset_closure (Set.mem_insert_of_mem _ h)
  simpa using S.mul_mem (S.zpow_mem hs n) ht

def halfNorm (d : W →* Multiplicative ℤ) (Q : ℝ) (hQ : 1 < Q) : W →* ℂˣ :=
  let u := Units.mk0 ((Real.sqrt Q : ℂ)⁻¹) (by
    have hp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))
  { toFun := fun a => u ^ (d a).toAdd
    map_one' := by simp
    map_mul' := by intros; simp [zpow_add] }

theorem halfNorm_inertia (d : W →* Multiplicative ℤ) (Q : ℝ) (hQ : 1 < Q)
    (u : d.ker) : halfNorm d Q hQ u = 1 := by
  simp [halfNorm, MonoidHom.mem_ker.mp u.property]

theorem halfNorm_frobenius (d : W →* Multiplicative ℤ) (Q : ℝ) (hQ : 1 < Q)
    (w : W) (hw : (d w).toAdd = 1) : (halfNorm d Q hQ w : ℂ)^2 = (Q : ℂ)⁻¹ := by
  simp [halfNorm,hw,inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ Q by linarith)]

theorem halfNorm_contracts (d : W →* Multiplicative ℤ) (Q : ℝ) (hQ : 1 < Q)
    (w : W) (hw : (d w).toAdd = 1) : ‖(halfNorm d Q hQ w : ℂ)^2‖ < 1 := by
  rw [halfNorm_frobenius d Q hQ w hw,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < Q)]
  exact inv_lt_one_of_one_lt₀ hQ

end
end ResearchSupport.Defs.Ramanujan.Integration
