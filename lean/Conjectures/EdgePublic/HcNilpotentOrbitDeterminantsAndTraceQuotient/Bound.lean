import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilOrb

theorem bound : ∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace F E]
      (j : M →L[F] E), Function.Surjective j →
      j.ker = Submodule.span F ({(1 : M)} : Set M) →
    (∃ s : E →L[F] M, j.comp s = ContinuousLinearMap.id F E ∧
      ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : M, IsNilpotent X → j X ∈ K →
          ∃ z : F, X = s (j X) + z • (1 : M) ∧ ‖z‖ ≤ C ∧
            Matrix.det (s (j X) + z • (1 : M)) = 0) := by
  intro F _ _ _ p a _ _ ha _ M E _ _ j hj hker
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have hr : LinearMap.range j.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hj
  have : FiniteDimensional F E :=
    LinearMap.finiteDimensional_of_surjective j.toLinearMap hr
  obtain ⟨r, hrj⟩ := LinearMap.exists_rightInverse_of_surjective j.toLinearMap hr
  let s : E →L[F] M := r.toContinuousLinearMap
  have hs (y : E) : j (s y) = y := DFunLike.congr_fun hrj y
  refine ⟨s, ContinuousLinearMap.ext hs, ?_⟩
  intro K hK
  let V : Set (F × E) := {w | Matrix.det (w.1 • s w.2 + (1 : M)) ≠ 0}
  have hV : IsOpen V := by
    exact isOpen_ne_fun
      ((continuous_fst.smul (s.continuous.comp continuous_snd)).add
        (continuous_const (y := (1 : M)))).matrix_det continuous_const
  have h0 : ({0} : Set F) ×ˢ K ⊆ V := by
    rintro ⟨t, y⟩ ⟨ht, _⟩
    change t = 0 at ht
    simp [V, ht]
  obtain ⟨u, v, hu, _, hzu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hu.mem_nhds (hzu (Set.mem_singleton (0 : F))))
  refine ⟨ε⁻¹, (inv_pos.mpr hε).le, ?_⟩
  intro X hX hKX
  have hd : Matrix.det X = 0 := by
    obtain ⟨n, hn⟩ := hX
    exact IsNilpotent.eq_zero ⟨n, by rw [← Matrix.det_pow, hn, Matrix.det_zero]⟩
  have hsub : X - s (j X) ∈ j.ker := by
    change j (X - s (j X)) = 0
    rw [map_sub, hs, sub_self]
  rw [hker, Submodule.mem_span_singleton] at hsub
  obtain ⟨z, hz⟩ := hsub
  have he : X = s (j X) + z • (1 : M) := by rw [hz, add_sub_cancel]
  refine ⟨z, he, ?_, by rw [← he, hd]⟩
  by_contra! hlarge
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hε) hlarge)
  have hu' : z⁻¹ ∈ u := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hlarge
  have hnz : Matrix.det (z⁻¹ • s (j X) + (1 : M)) ≠ 0 :=
    huv (show (z⁻¹, j X) ∈ u ×ˢ v from ⟨hu', hKv hKX⟩)
  apply hnz
  have hscale : z⁻¹ • X = z⁻¹ • s (j X) + (1 : M) := by
    calc
      _ = z⁻¹ • (s (j X) + z • (1 : M)) := congrArg (z⁻¹ • ·) he
      _ = _ := by rw [smul_add, inv_smul_smul₀ hz0]
  rw [← hscale, Matrix.det_smul, hd, mul_zero]

end NilOrb
end
