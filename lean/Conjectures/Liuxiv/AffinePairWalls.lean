import Mathlib

theorem Conjectures.Liuxiv.AffinePairWalls : (∀ (q z : ℂ), q ≠ 0 → q ≠ 1 → q ≠ -1 → z ≠ 0 →
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, q; 1, q-1]
  let U := fun w : ℂ => !![q-1, q/w; w, 0]
  let J := ((q-1)*z) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1-z) • T
  (T + 1) * (T - q • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
  (U z + 1) * (U z - q • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
  J * T = T * J ∧ J * U z = U z⁻¹ * J ∧
  ((∀ W : Submodule ℂ (Fin 2 → ℂ),
    (∀ v ∈ W, T.mulVec v ∈ W) → (∀ v ∈ W, (U z).mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤) ↔ z ≠ -1 ∧ z ≠ q ∧ z ≠ q⁻¹)) := by
  intro q z hq0 hq1 hqm1 hz0 T U J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, U, J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · constructor
    · intro hirr
      have hbad1 : z = -1 ∨ z = q → False := by
        intro hz
        let v0 : Fin 2 → ℂ := ![1, 1]
        let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {v0}
        have hT : ∀ v ∈ W, T.mulVec v ∈ W := by
          intro v hv
          rw [Submodule.mem_span_singleton] at hv
          rcases hv with ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨c * q, ?_⟩
          ext i; fin_cases i <;>
            simp [T, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        have hU : ∀ v ∈ W, (U z).mulVec v ∈ W := by
          intro v hv
          rw [Submodule.mem_span_singleton] at hv
          rcases hv with ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨c * z, ?_⟩
          rcases hz with rfl | rfl <;>
            (ext i; fin_cases i <;>
              simp [U, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring)
        rcases hirr W hT hU with hbot | htop
        · have hmem : v0 ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
            hbot ▸ Submodule.subset_span (Set.mem_singleton v0)
          have h0 : v0 0 = 0 := by simpa using congr_fun hmem 0
          norm_num [v0] at h0
        · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ W := htop ▸ Submodule.mem_top
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have h0 : c = 1 := by simpa [v0] using congr_fun hc 0
          have h1 : c = 0 := by simpa [v0] using congr_fun hc 1
          exact one_ne_zero (h0.symm.trans h1)
      have hbad2 : z = q⁻¹ → False := by
        intro hz
        subst hz
        let v0 : Fin 2 → ℂ := ![-q, 1]
        let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {v0}
        have hT : ∀ v ∈ W, T.mulVec v ∈ W := by
          intro v hv
          rw [Submodule.mem_span_singleton] at hv
          rcases hv with ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨-c, ?_⟩
          ext i; fin_cases i <;>
            simp [T, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        have hU : ∀ v ∈ W, (U q⁻¹).mulVec v ∈ W := by
          intro v hv
          rw [Submodule.mem_span_singleton] at hv
          rcases hv with ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨-c, ?_⟩
          ext i; fin_cases i <;>
            simp [U, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
        rcases hirr W hT hU with hbot | htop
        · have hmem : v0 ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
            hbot ▸ Submodule.subset_span (Set.mem_singleton v0)
          have h1 : v0 1 = 0 := by simpa using congr_fun hmem 1
          norm_num [v0] at h1
        · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ W := htop ▸ Submodule.mem_top
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have h0 : c * (-q) = 1 := by simpa [v0] using congr_fun hc 0
          have h1 : c = 0 := by simpa [v0] using congr_fun hc 1
          simp [h1] at h0
      exact ⟨fun h => hbad1 (Or.inl h), fun h => hbad1 (Or.inr h), hbad2⟩
    · rintro ⟨hzm1, hzq, hzqinv⟩ W hT hU
      by_contra h
      have hbot : W ≠ ⊥ := fun hb => h (Or.inl hb)
      have htop : W ≠ ⊤ := fun ht => h (Or.inr ht)
      have hpos : 0 < Module.finrank ℂ W :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
      have hlt : Module.finrank ℂ W < 2 := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
        simpa [Module.finrank_pi] using this
      have hdim : Module.finrank ℂ W = 1 := by omega
      obtain ⟨⟨v, hvW⟩, hv0, hspan⟩ := (finrank_eq_one_iff' (K := ℂ) (V := W)).mp hdim
      have hTv : ∃ a : ℂ, T.mulVec v = a • v := by
        obtain ⟨a, ha⟩ := hspan ⟨T.mulVec v, hT v hvW⟩
        exact ⟨a, (congrArg Subtype.val ha).symm⟩
      have hUv : ∃ b : ℂ, (U z).mulVec v = b • v := by
        obtain ⟨b, hb⟩ := hspan ⟨(U z).mulVec v, hU v hvW⟩
        exact ⟨b, (congrArg Subtype.val hb).symm⟩
      rcases hTv with ⟨a, ha⟩
      rcases hUv with ⟨b, hb⟩
      have hT0 : q * v 1 = a * v 0 := by
        simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun ha 0
      have hT1 : v 0 + (q - 1) * v 1 = a * v 1 := by
        simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun ha 1
      have hU0 : (q - 1) * v 0 + q / z * v 1 = b * v 0 := by
        simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hb 0
      have hU1 : z * v 0 = b * v 1 := by
        simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hb 1
      have hv1 : v 1 ≠ 0 := by
        intro h1
        have h0 : v 0 = 0 := by simpa [h1] using hT1
        apply hv0
        apply Subtype.ext
        ext i; fin_cases i <;> assumption
      have hTpoly : (v 0 - v 1) * (v 0 + q * v 1) = 0 := by
        linear_combination v 0 * hT1 - v 1 * hT0
      have hUpoly : z ^ 2 * v 0 ^ 2 - (q - 1) * z * v 0 * v 1 - q * v 1 ^ 2 = 0 := by
        have hU0' : z * (q - 1) * v 0 + q * v 1 = z * v 0 * b := by
          have := congrArg (z * ·) hU0
          field_simp at this
          linear_combination this
        linear_combination z * v 0 * hU1 - v 1 * hU0'
      rcases mul_eq_zero.mp hTpoly with hcase | hcase
      · have heq : v 0 = v 1 := sub_eq_zero.mp hcase
        have hfac : v 1 ^ 2 * ((z + 1) * (z - q)) = 0 := by
          rw [heq] at hUpoly
          linear_combination hUpoly
        rcases mul_eq_zero.mp hfac with hv1sq | hzfac
        · exact hv1 (eq_zero_of_pow_eq_zero hv1sq)
        · rcases mul_eq_zero.mp hzfac with hz1 | hz2
          · exact hzm1 (by linear_combination hz1)
          · exact hzq (sub_eq_zero.mp hz2)
      · have heq : v 0 = -q * v 1 := by linear_combination hcase
        have hfac : q * v 1 ^ 2 * ((z + 1) * (q * z - 1)) = 0 := by
          rw [heq] at hUpoly
          linear_combination hUpoly
        rcases mul_eq_zero.mp hfac with hqv1 | hzfac
        · rcases mul_eq_zero.mp hqv1 with hq | hv1sq
          · exact hq0 hq
          · exact hv1 (eq_zero_of_pow_eq_zero hv1sq)
        · rcases mul_eq_zero.mp hzfac with hz1 | hz2
          · exact hzm1 (by linear_combination hz1)
          · exact hzqinv (eq_inv_of_mul_eq_one_right (by linear_combination hz2))
