import Mathlib

theorem Conjectures.EdgePublic.HcConjugationLimitEntryVanishing : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
    (g h : Matrix (Fin n) (Fin n) F),
    Filter.Tendsto
      (fun s : F =>
        ((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) * g *
        ((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s⁻¹ ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
      (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds h) →
    ∀ i j, w i < w j →
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * g * (A : Matrix (Fin n) (Fin n) F)) i j = 0) := by
  intro F _ n A w g h ht i j hij
  let M := A.inv * g * A.val
  let l := nhdsWithin (0:F) ({0}ᶜ : Set F)
  let D := fun s : F => Matrix.diagonal (fun i => s ^ w i)
  have hn : ∀ᶠ s : F in l, s ≠ 0 := self_mem_nhdsWithin
  have hc : Filter.Tendsto (fun s => D s * M * D s⁻¹) l
      (nhds (A.inv * h * A.val)) := by
    have hh := ((tendsto_const_nhds (x := A.inv)).mul ht).mul (tendsto_const_nhds (x := A.val))
    apply hh.congr'
    exact Filter.Eventually.of_forall fun s => by
      change A.inv * (A.val * D s * A.inv * g * (A.val * D s⁻¹ * A.inv)) * A.val =
        D s * M * D s⁻¹
      unfold M
      simp only [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
      rw [← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
  have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc i) j
  have h0 : Filter.Tendsto (fun s : F => s) l (nhds 0) := nhdsWithin_le_nhds
  have hh := (h0.pow (w j - w i).toNat).mul he
  rw [zero_pow (by omega : (w j-w i).toNat ≠ 0),zero_mul] at hh
  have eq : Filter.Tendsto (fun _ : F => M i j) l (nhds 0) := by
    apply hh.congr'
    filter_upwards [hn] with s hs
    simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hij.le),zpow_sub₀ hs, inv_zpow]
    have h1 := zpow_ne_zero (w i) hs
    have h2 := zpow_ne_zero (w j) hs
    field_simp
  exact tendsto_nhds_unique (tendsto_const_nhds (x := M i j)) eq
