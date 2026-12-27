import Mathlib

theorem Conjectures.GeneralizedRamanujan.GeometricDetwist : (by
  classical
  exact ∀ (G : Type) [Group G] (d : G →* Multiplicative ℤ) (χ : G →* ℂˣ) (F : G) (r : ℕ) (R : G →* Matrix (Fin r) (Fin r) ℂ), (d F).toAdd = 1 → 0 < r → (∀ g, (R g).det = (χ g : ℂ)) → (Set.image χ (d.ker : Set G)).Finite → ∃ (z : ℂˣ) (S : G →* Matrix (Fin r) (Fin r) ℂ), z^r = χ F ∧ (∀ g, S g = ((z : ℂ) ^ (-(d g).toAdd)) • R g) ∧ Set.range (fun g => (S g).det) = Set.image (fun g => (R g).det) (d.ker : Set G) ∧ (Set.range (fun g => (S g).det)).Finite) := by
  classical
  intro G _ d χ F r R hdF hr hdet hfin
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (χ F : ℂ) hr
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hr)] at hw
    exact (χ F).ne_zero hw.symm
  let z : ℂˣ := Units.mk0 w hw0
  have hz_pow : z ^ r = χ F := by
    ext; simpa [z] using hw
  let S : G →* Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun g => ((z : ℂ) ^ (-(d g).toAdd)) • R g
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul d, map_mul R, toAdd_mul, neg_add, zpow_add₀ z.ne_zero, smul_mul_smul_comm] }
  have hSdet : ∀ g : G, (S g).det = (R (g * F ^ (-(d g).toAdd))).det := by
    intro g
    dsimp [S]
    rw [Matrix.det_smul, Fintype.card_fin, hdet g, hdet (g * F ^ (-(d g).toAdd)),
        map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, ← hz_pow, Units.val_pow_eq_pow_val]
    have hpow : ((z : ℂ) ^ (-(d g).toAdd)) ^ r = ((z : ℂ) ^ r) ^ (-(d g).toAdd) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [hpow, mul_comm]
  have hrange : Set.range (fun g => (S g).det) = Set.image (fun g => (R g).det) (d.ker : Set G) := by
    ext c
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * F ^ (-(d g).toAdd), ?_, (hSdet g).symm⟩
      change d (g * F ^ (-(d g).toAdd)) = 1
      apply toAdd_eq_zero.mp
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hdF]
      simp
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g, ?_⟩
      have hdg : (d g).toAdd = 0 := by
        have h1 : d g = 1 := hg
        simp [h1]
      dsimp [S]
      simp [hdg]
  have hfin_range : (Set.range (fun g => (S g).det)).Finite := by
    rw [hrange]
    have hsub : Set.image (fun g => (R g).det) (d.ker : Set G) =
        Set.image (fun u : ℂˣ => (u : ℂ)) (Set.image χ (d.ker : Set G)) := by
      rw [Set.image_image]
      exact Set.image_congr fun g _ => hdet g
    rw [hsub]
    exact hfin.image _
  exact ⟨z, S, hz_pow, fun _ => rfl, hrange, hfin_range⟩
