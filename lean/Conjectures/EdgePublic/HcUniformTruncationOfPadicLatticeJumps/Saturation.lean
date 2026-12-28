import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Jump

private theorem coord_norm {p r : ℕ} [Fact p.Prime] {x : Fin r → ℚ_[p]}
    (hx : x ∈ Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : Fin r → ℚ_[p])))
    (j : Fin r) : ‖x j‖ ≤ 1 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    simp only [Pi.single_apply]
    split <;> simp
  | zero => simp
  | add x y _ _ hx hy => exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    change ‖(c : ℚ_[p]) * x j‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.property).trans hx

private theorem coeff_norm {p t D : ℕ} [Fact p.Prime] (M : Matrix (Fin t) (Fin t) ℤ)
    (hd : ¬ (p : ℤ)^(D+1) ∣ M.det) (c : Fin t → ℚ_[p])
    (hc : ∀ j, ‖Matrix.vecMul c ((Int.castRingHom ℚ_[p]).mapMatrix M) j‖ ≤ 1)
    (i : Fin t) : ‖(p : ℚ_[p])^D * c i‖ ≤ 1 := by
  let f := Int.castRingHom ℚ_[p]
  have hm : f.mapMatrix M * f.mapMatrix M.adjugate = (M.det : ℚ_[p]) • (1 : Matrix (Fin t) (Fin t) ℚ_[p]) := by
    rw [← map_mul, Matrix.mul_adjugate]
    ext j k
    change (((M.det • (1 : Matrix (Fin t) (Fin t) ℤ)) j k : ℤ) : ℚ_[p]) = _
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.one_apply]
  have hh : ‖Matrix.vecMul (Matrix.vecMul c (f.mapMatrix M)) (f.mapMatrix M.adjugate) i‖ ≤ 1 := by
    rw [Matrix.vecMul_apply, dotProduct]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one (M.adjugate j i))).trans (hc j)
  rw [Matrix.vecMul_vecMul, hm, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply,
    smul_eq_mul, norm_mul] at hh
  have hle : ‖(p : ℚ_[p])^D‖ ≤ ‖(M.det : ℚ_[p])‖ := by
    rw [Padic.norm_p_pow]
    by_contra! h
    apply hd
    rw [← Padic.norm_int_le_pow_iff_dvd (p := p)]
    rw [Padic.norm_lt_pow_iff_norm_le_pow_sub_one] at h
    rw [Nat.cast_add, Nat.cast_one]
    rw [show -((D : ℤ) + 1) = -(D : ℤ) - 1 by omega]
    exact h
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hh

theorem saturation : ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ) (D : ℕ),
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    (∀ t : ℕ, ∀ I : Fin t ↪ Fin h, LinearIndependent ℚ_[p] (v ∘ I) →
      ∃ J : Fin t ↪ Fin r,
      ¬ ((p : ℤ)^(D+1) ∣ (Matrix.of fun x y => a (I x) (J y)).det)) →
    ∀ (H : Set (Fin h)) (b : ℕ),
      (∃ B : Set (Fin h), B ⊆ H ∧ LinearIndependent ℚ_[p] (fun i : B => v i) ∧
        Submodule.span ℚ_[p] (v '' B) = Submodule.span ℚ_[p] (v '' H) ∧
        ∀ x ∈ Submodule.span ℚ_[p] (v '' H),
          (p : ℚ_[p]) ^ b • x ∈ Z →
          (p : ℚ_[p]) ^ (b+D) • x ∈ Submodule.span ℤ_[p] (v '' B)) := by
  intro p hp h r a D v E Z hminor H b
  obtain ⟨B, hBH, _, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ_[p] v) (Set.empty_subset H)
  have hs : Submodule.span ℚ_[p] (v '' B) = Submodule.span ℚ_[p] (v '' H) :=
    le_antisymm (Submodule.span_mono (Set.image_mono hBH)) (Submodule.span_le.mpr hspan)
  refine ⟨B, hBH, hli, hs, ?_⟩
  let t := Fintype.card B
  let e : Fin t ≃ B := (Fintype.equivFin B).symm
  let I : Fin t ↪ Fin h := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  have hi : LinearIndependent ℚ_[p] (v ∘ I) :=
    (show LinearIndependent ℚ_[p] (fun i : B => v i) from hli).comp e e.injective
  obtain ⟨J, hd⟩ := hminor t I hi
  have hr : Set.range (v ∘ I) = v '' B := by
    rw [Set.range_comp]
    have hI : Set.range I = B := by
      ext i
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).property
      · intro h
        obtain ⟨j, hj⟩ := e.surjective ⟨i, h⟩
        exact ⟨j, congrArg Subtype.val hj⟩
    rw [hI]
  intro x hx hz
  rw [← hs, ← hr] at hx
  have hx' := (Submodule.span ℚ_[p] (Set.range (v ∘ I))).smul_mem ((p : ℚ_[p])^b) hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).mp hx'
  let M := Matrix.of fun i j => a (I i) (J j)
  have hc' : ∀ j, ‖Matrix.vecMul c ((Int.castRingHom ℚ_[p]).mapMatrix M) j‖ ≤ 1 := by
    intro j
    have hval := coord_norm hz (J j)
    rw [← hc, Finset.sum_apply] at hval
    exact hval
  rw [← hr, pow_add, mul_comm, mul_smul, ← hc, Finset.smul_sum]
  apply (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mpr
  refine ⟨fun i => ⟨_, coeff_norm M hd c hc' i⟩, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul]
  rfl

end Jump
