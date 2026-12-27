import Conjectures.TriangleLogSaving.Zd04.Collision.Kernel

open MeasureTheory ZetaWindow

namespace HalfLog.Collision

noncomputable def moment (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, x ^ (2 * j) * f x

theorem moment_zero (f : ℝ → ℝ) : moment 0 f = ∫ x, f x := by
  simp [moment]

theorem moment_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) (j : ℕ) :
    moment j (fun x ↦ f x + g x) = moment j f + moment j g := by
  simp only [moment, mul_add]
  exact integral_add (moment_integrable hf _) (moment_integrable hg _)

theorem moment_scale (f : ℝ → ℝ) (a : ℝ) (j : ℕ) :
    moment j (fun x ↦ a * f x) = a * moment j f := by
  unfold moment
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_left_comm _ _ _)

private theorem moment_sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ}
    (hF : ∀ i, ker (F i)) (a : ι → ℝ) (j : ℕ) :
    moment j (∑ i, fun x ↦ a i * F i x) = ∑ i, a i * moment j (F i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x : ℝ ↦ x ^ (2 * j) * (a i * F i x)) :=
    moment_integrable (scale (hF i) (a i)) _
  simp only [moment, Finset.sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ moment_scale (F i) (a i) j

/- Use the elements of M themselves as indices. At a selected node the
corresponding coefficient can be recovered from the linear combination. -/
theorem perturbation {r : ℕ} {M : Finset ℕ} (hcard : M.card = r + 2)
    (hpos : ∀ n ∈ M, 1 ≤ n) (F : M → ℝ → ℝ) (hF : ∀ i, ker (F i))
    (hdiag : ∀ i, F i (node i.val) = 1)
    (hoff : ∀ i, ∀ n : ℕ, 1 ≤ n → n ≠ i.val → F i (node n) = 0) :
    ∃ w : ℝ → ℝ, ker w ∧ (∀ j : ℕ, j ≤ r → moment j w = 0) ∧
      (∀ n : ℕ, 1 ≤ n → n ∉ M → w (node n) = 0) ∧
      ∃ k ∈ M, w (node k) ≠ 0 := by
  let V (i : M) (j : Fin (r + 1)) := moment j.val (F i)
  have hdep : ¬LinearIndependent ℝ V := by
    intro hlin
    have h := hlin.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin, hcard] at h
    omega
  obtain ⟨a, ha, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let w : ℝ → ℝ := ∑ i : M, fun x ↦ a i * F i x
  have hw (x : ℝ) : w x = ∑ i : M, a i * F i x := by
    simp only [w, Finset.sum_apply]
  refine ⟨w, ?_, ?_, ?_, k.val, k.property, ?_⟩
  · unfold w
    exact Finset.sum_induction_nonempty _ ker (fun _ _ hu hv ↦ add hu hv)
      ⟨k, Finset.mem_univ k⟩ (fun i _ ↦ scale (hF i) (a i))
  · intro j hj
    unfold w
    rw [moment_sum hF]
    simpa only [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun ha (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (r + 1))
  · intro n hn hout
    rw [hw]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : n ≠ i.val := fun e ↦ hout (e.symm ▸ i.property)
    rw [hoff i n hn hne, mul_zero]
  · rw [hw, Finset.sum_eq_single_of_mem k (Finset.mem_univ k), hdiag, mul_one]
    · exact hk
    · intro i _ hik
      have hne : k.val ≠ i.val := fun e ↦ hik (Subtype.ext e.symm)
      rw [hoff i k.val (hpos _ k.property) hne, mul_zero]

end HalfLog.Collision
