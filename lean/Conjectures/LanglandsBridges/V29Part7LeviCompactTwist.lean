import Mathlib

theorem Conjectures.LanglandsBridges.V29Part7LeviCompactTwist : (by
  classical
  exact
    ∀ (k I X : Type) [NontriviallyNormedField k] [ProperSpace k]
      [Fintype I] [DecidableEq I] [CommGroup X] (w : I → X) (c : X →* kˣ)
      (d : ℕ) (A : Matrix I I k),
      Subgroup.closure (Set.range w) = ⊤ → d ≠ 0 → IsUnit A →
      let D := Matrix.diagonal fun i => (c (w i)).val
      Commute A D →
      IsCompact (closure (Set.range fun n : ℤ => A ^ n)) →
      IsCompact (closure (Set.range fun n : ℤ => (D^d * A) ^ n)) →
      (∀ x : X, ‖(c x).val‖ = 1) ∧
        IsCompact (closure (Set.range fun n : ℤ => fun x : X => (c x).val ^ n))) := by
  classical
  intro k I X _ _ _ _ _ w c d A hgen hd hA D hcomm hKA hKDA
  let diagHom : (I → kˣ) →* (Matrix I I k)ˣ :=
    { toFun := fun f =>
        { val := Matrix.diagonal fun i => (f i).val
          inv := Matrix.diagonal fun i => (f i)⁻¹.val
          val_inv := by
            rw [Matrix.diagonal_mul_diagonal]
            simp [← Matrix.diagonal_one]
          inv_val := by
            rw [Matrix.diagonal_mul_diagonal]
            simp [← Matrix.diagonal_one] }
      map_one' := by
        ext i j
        simp [Matrix.diagonal_one]
      map_mul' := fun f g => by
        ext i j
        change (Matrix.diagonal fun i => (f i * g i).val) i j =
          (Matrix.diagonal (fun i => (f i).val) * Matrix.diagonal (fun i => (g i).val)) i j
        rw [Matrix.diagonal_mul_diagonal]
        simp }
  let uA : (Matrix I I k)ˣ := hA.unit
  let uD : (Matrix I I k)ˣ := diagHom (fun i => c (w i))
  have hunit_zpow : ∀ (u : (Matrix I I k)ˣ) (n : ℤ), (u.val) ^ n = (u ^ n).val := by
    intro u n
    have hinv_eq : (u.val)⁻¹ = (u⁻¹).val := by
      exact Matrix.inv_eq_right_inv u.val_inv
    cases n with
    | ofNat m =>
      simp [Units.val_pow_eq_pow_val]
    | negSucc m =>
      simp only [zpow_negSucc]
      rw [← Units.val_pow_eq_pow_val]
      exact Matrix.inv_eq_right_inv (u ^ (m + 1)).val_inv
  have hcomm_u : Commute uA uD := by
    apply Units.ext
    exact hcomm
  have hD_pow_eq : ∀ n : ℤ, (D ^ d) ^ n = (D ^ d * A) ^ n * A ^ (-n) := by
    intro n
    have h1 : D ^ d = (uD ^ d).val := rfl
    have h2 : A = uA.val := rfl
    have hcomm_d : Commute (uD ^ d) uA := (hcomm_u.symm).pow_left d
    rw [h1, h2, ← Units.val_mul, hunit_zpow, hunit_zpow, hunit_zpow, ← Units.val_mul]
    congr 1
    rw [hcomm_d.mul_zpow, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  let K : Set (Matrix I I k) :=
    (fun p : Matrix I I k × Matrix I I k => p.1 * p.2) ''
      (closure (Set.range fun n : ℤ => (D ^ d * A) ^ n) ×ˢ
       closure (Set.range fun n : ℤ => A ^ n))
  have hK : IsCompact K := by
    exact (hKDA.prod hKA).image (continuous_fst.mul continuous_snd)
  have hD_mem_K : ∀ n : ℤ, (D ^ d) ^ n ∈ K := by
    intro n
    refine ⟨((D ^ d * A) ^ n, A ^ (-n)), ?_, (hD_pow_eq n).symm⟩
    exact ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨-n, rfl⟩⟩
  have hnorm_gen : ∀ i : I, ‖(c (w i)).val‖ = 1 := by
    intro i
    have hKi : IsCompact ((fun M : Matrix I I k => M i i) '' K) :=
      hK.image ((continuous_apply i).comp (continuous_apply i))
    obtain ⟨C, hC⟩ := hKi.isBounded.subset_closedBall (0 : k)
    have hbd : ∀ n : ℤ, ‖(c (w i)).val‖ ^ ((d : ℤ) * n) ≤ C := by
      intro n
      have hmem : ((D ^ d) ^ n) i i ∈ (fun M : Matrix I I k => M i i) '' K :=
        ⟨(D ^ d) ^ n, hD_mem_K n, rfl⟩
      have hle := hC hmem
      simp only [Metric.mem_closedBall, dist_zero_right] at hle
      have hval : ((D ^ d) ^ n) i i = (c (w i)).val ^ ((d : ℤ) * n) := by
        have h1 : (D ^ d) ^ n = ((uD ^ d) ^ n).val := hunit_zpow (uD ^ d) n
        rw [h1, ← zpow_natCast, ← zpow_mul, show uD ^ ((d : ℤ) * n) = diagHom (fun j => (c (w j)) ^ ((d : ℤ) * n)) by
          rw [← map_zpow]; rfl]
        change (Matrix.diagonal fun j => ((c (w j)) ^ ((d : ℤ) * n)).val) i i = _
        simp
      rw [hval, norm_zpow] at hle
      exact hle
    have hpos : 0 < ‖(c (w i)).val‖ := norm_pos_iff.mpr (Units.ne_zero (c (w i)))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv_gt : 1 < ‖(c (w i)).val‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
      have hpow_gt : 1 < (‖(c (w i)).val‖⁻¹) ^ d := one_lt_pow₀ hinv_gt hd
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hpow_gt
      have hb := hbd (-(m : ℤ))
      have heq : ‖(c (w i)).val‖ ^ ((d : ℤ) * (-(m : ℤ))) = ((‖(c (w i)).val‖⁻¹) ^ d) ^ m := by
        rw [← pow_mul, mul_neg, zpow_neg, inv_pow]
        norm_cast
      linarith
    · have hpow_gt : 1 < ‖(c (w i)).val‖ ^ d := one_lt_pow₀ hgt hd
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hpow_gt
      have hb := hbd (m : ℤ)
      have heq : ‖(c (w i)).val‖ ^ ((d : ℤ) * (m : ℤ)) = (‖(c (w i)).val‖ ^ d) ^ m := by
        rw [← pow_mul]
        norm_cast
      linarith
  have hnorm : ∀ x : X, ‖(c x).val‖ = 1 := by
    let H : Subgroup X :=
      { carrier := {x : X | ‖(c x).val‖ = 1}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          change ‖(c (x * y)).val‖ = 1
          rw [map_mul, Units.val_mul, norm_mul, hx, hy, mul_one]
        inv_mem' := fun {x} hx => by
          change ‖(c x⁻¹).val‖ = 1
          rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hx, inv_one] }
    have hle : Subgroup.closure (Set.range w) ≤ H := by
      refine (Subgroup.closure_le H).mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hnorm_gen i
    intro x
    have hx : x ∈ H := hle (by rw [hgen]; trivial)
    exact hx
  refine ⟨hnorm, ?_⟩
  let S : Set (X → k) := Set.univ.pi fun _ : X => Metric.sphere (0 : k) 1
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hsub : Set.range (fun n : ℤ => fun x : X => (c x).val ^ n) ⊆ S := by
    rintro _ ⟨n, rfl⟩ x _
    simp [norm_zpow, hnorm x]
  exact hS_compact.of_isClosed_subset isClosed_closure (closure_minimal hsub hS_compact.isClosed)
