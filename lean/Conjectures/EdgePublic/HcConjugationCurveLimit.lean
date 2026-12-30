import Mathlib

theorem Conjectures.EdgePublic.HcConjugationCurveLimit : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
    (g : Matrix (Fin n) (Fin n) F),
    (∀ i j, w i < w j →
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * g * (A : Matrix (Fin n) (Fin n) F)) i j = 0) →
    Filter.Tendsto
      (fun s : F =>
        ((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) * g *
        ((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s⁻¹ ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds ((A : Matrix (Fin n) (Fin n) F) *
        Matrix.of (fun i j =>
          if w i = w j then
            ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * g * (A : Matrix (Fin n) (Fin n) F)) i j
          else 0) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))) := by
  classical
  intro F _ n A w g h
  let M := A.inv * g * A.val
  let f := fun s : F => Matrix.diagonal (fun i => s ^ w i) * M *
    Matrix.diagonal (fun i => s⁻¹ ^ w i)
  let R := Matrix.of fun i j => if w i = w j then M i j else 0
  let l := nhdsWithin (0:F) ({0}ᶜ : Set F)
  have hn : ∀ᶠ s : F in l, s ≠ 0 := self_mem_nhdsWithin
  have ht : Filter.Tendsto f l (nhds R) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [f,R,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply]
    by_cases hij : w i < w j
    · have e : M i j = 0 := h i j hij
      simp [e,hij.ne,tendsto_const_nhds]
    have he : (fun s : F => s ^ w i * M i j * s⁻¹ ^ w j) =ᶠ[l]
        (fun s : F => s ^ (w i - w j).toNat * M i j) := by
      filter_upwards [hn] with s hs
      rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (not_lt.mp hij)),
        zpow_sub₀ hs, inv_zpow,div_eq_mul_inv]
      ring
    apply Filter.Tendsto.congr' he.symm
    by_cases eq : w i = w j
    · simp [eq,tendsto_const_nhds]
    · have hh : 0 < (w i - w j).toNat := by omega
      have h0 : Filter.Tendsto (fun s : F => s) l (nhds 0) := nhdsWithin_le_nhds
      simpa [eq,zero_pow hh.ne'] using (h0.pow (w i - w j).toNat).mul
        (tendsto_const_nhds (x := M i j))
  have hh := ((tendsto_const_nhds (x := A.val)).mul ht).mul
    (tendsto_const_nhds (x := A.inv))
  simpa only [f,R,M,Matrix.mul_assoc] using! hh
