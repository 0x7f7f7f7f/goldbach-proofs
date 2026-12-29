import Mathlib

namespace CoSplit

open scoped Matrix

private theorem unitRoot {k : Type} [Field k] [IsAlgClosed k] (x : kˣ)
    (d : ℤ) (hd : d ≠ 0) : ∃ t : kˣ, t ^ d = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Int.natAbs_pos.mpr hd)
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow (Int.natAbs_pos.mpr hd).ne'] at hz
    exact x.ne_zero hz.symm
  let t := Units.mk0 z hn
  have ht : t ^ |d| = x := by
    rw [← Int.natCast_natAbs, zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  rcases le_total 0 d with hp | hm
  · exact ⟨t, by rwa [abs_of_nonneg hp] at ht⟩
  · refine ⟨t⁻¹, ?_⟩
    rwa [abs_of_nonpos hm, zpow_neg, ← inv_zpow] at ht

theorem split (k : Type) [Field k] [IsAlgClosed k] (r s : ℕ)
    (a : Matrix (Fin r) (Fin s) ℤ) (c : Matrix (Fin s) (Fin r) ℤ) (hd : (a * c).det ≠ 0)
    (H : Subgroup (Fin s → kˣ))
    (hc : ∀ i : Fin r, ∀ t : kˣ, (fun j => t ^ c j i) ∈ H)
    (ha : ∀ v : Fin s → ℤ, (∀ i, ∑ j, a i j * v j = 0) → ∀ t : kˣ, (fun j => t ^ v j) ∈ H) :
    H = ⊤
    := by
  have col (u : Fin r → ℤ) (t : kˣ) : (fun j => t ^ (c *ᵥ u) j) ∈ H := by
    suffices ∀ S : Finset (Fin r), (fun j => t ^ (∑ i ∈ S, c j i * u i)) ∈ H from
      this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact H.one_mem
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, zpow_add, zpow_mul]
      exact H.mul_mem (H.zpow_mem (hc i t) (u i)) ih
  have scaled (v : Fin s → ℤ) (t : kˣ) :
      (fun j => t ^ ((a * c).det • v) j) ∈ H := by
    let u := (a * c).adjugate *ᵥ (a *ᵥ v)
    have hz : a *ᵥ ((a * c).det • v - c *ᵥ u) = 0 := by
      unfold u
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec u a c,
        Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self]
    have h := ha _ (fun i => congrFun hz i) t
    convert H.mul_mem h (col u t) using 1
    funext j
    simp only [Pi.mul_apply, Pi.sub_apply, ← zpow_add, sub_add_cancel]
  rw [Subgroup.eq_top_iff']
  intro x
  have each (i : Fin s) : (fun j => if i = j then x i else 1) ∈ H := by
    obtain ⟨t, ht⟩ := unitRoot (x i) _ hd
    convert scaled (fun j => if i = j then 1 else 0) t using 1
    funext j
    by_cases h : i = j <;> simp [h, ht]
  convert H.prod_mem (t := Finset.univ) (fun i _ => each i) using 1
  funext j
  simp [Finset.prod_apply]

end CoSplit
