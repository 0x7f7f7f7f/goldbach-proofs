import Mathlib

namespace CoSplit
open scoped commutatorElement

private theorem power_diff (k : Type) [Field k] [IsAlgClosed k] (m : ℤ) (hm : m ≠ 0) :
    ∃ z : kˣ, z ^ m ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (Int.natAbs_pos.mpr hm)
  have hyn : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hm).ne'] at hy
    exact hx.1 hy.symm
  refine ⟨Units.mk0 y hyn, fun e => hx.2 ?_⟩
  have h : (Units.mk0 y hyn) ^ m.natAbs = 1 := by
    rw [← zpow_natCast, Int.natCast_natAbs]
    rcases abs_choice m with h | h <;> simp [h, e]
  exact hy.symm.trans (by simpa using congrArg Units.val h)

theorem derived (k G : Type) [Field k] [IsAlgClosed k] [Group G] (r s : ℕ)
    (T : (Fin s → kˣ) →* G)
      (x : Fin r → Bool → k → G)
      (a : Matrix (Fin r) (Fin s) ℤ) (c : Matrix (Fin s) (Fin r) ℤ)
    (hd : (a * c).det ≠ 0) :
    let U := Subgroup.closure {g | ∃ i e t, g = x i e t}
    let wt := fun (i : Fin r) (z : Fin s → kˣ) => ∏ j, z j ^ a i j
    (∀ i e t u, x i e (t+u) = x i e t * x i e u) →
    (∀ i e t z, T z * x i e t * (T z)⁻¹ =
      x i e (((if e = true then wt i z else (wt i z)⁻¹ : kˣ) : k) * t)) →
    U ≤ commutator G := by
  intro U wt hadd hact
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, e, t, rfl⟩
  have hex : ∃ j, a i j ≠ 0 := by
    by_contra! h
    apply hd
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [Matrix.mul_apply, h])
  obtain ⟨j, hj⟩ := hex
  obtain ⟨z, hz⟩ := power_diff k _ hj
  let u : Fin s → kˣ := fun l => if l = j then z else 1
  have hw : wt i u = z ^ a i j := by
    unfold wt
    rw [Finset.prod_eq_single j]
    · simp [u]
    · intro l _ hl
      simp [u, hl]
    · simp
  let q : kˣ := if e = true then wt i u else (wt i u)⁻¹
  have hq : (q : k) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    change (q : k) ≠ ((1 : kˣ) : k)
    rw [Ne, Units.val_inj]
    cases e <;> simp [q, hw, hz]
  let w := t / ((q : k) - 1)
  have h : ⁅T u, x i e w⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [commutatorElement_def, hact] at h
  have he : (q : k) * w = t + w := by
    dsimp [w]
    field_simp
    ring
  change x i e ((q : k) * w) * (x i e w)⁻¹ ∈ commutator G at h
  rwa [he, hadd, mul_inv_cancel_right] at h

theorem reverse {G : Type} [Group G] (Z U : Subgroup G) (hz : Z ≤ Subgroup.center G)
    (hs : ∀ g, ∃ z ∈ Z, ∃ u ∈ U, z * u = g) : commutator G ≤ U := by
  have aux (z : G) (h : z ∈ Z) (a b : G) : ⁅z * a, b⁆ = ⁅a,b⁆ := by
    simp only [commutatorElement_def]
    rw [show z * a * b * (z * a)⁻¹ = z * (a*b*a⁻¹) * z⁻¹ by group,
      ← Subgroup.mem_center_iff.mp (hz h) _, mul_inv_cancel_right]
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ k _
  obtain ⟨z, hz', u, hu, rfl⟩ := hs g
  obtain ⟨w, hw, v, hv, rfl⟩ := hs k
  rw [aux z hz', ← commutatorElement_inv, aux w hw, commutatorElement_inv, commutatorElement_def]
  exact U.mul_mem (U.mul_mem (U.mul_mem hu hv) (U.inv_mem hu)) (U.inv_mem hv)

end CoSplit
