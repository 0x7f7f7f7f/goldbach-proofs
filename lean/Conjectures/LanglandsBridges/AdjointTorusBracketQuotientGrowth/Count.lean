import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Weights

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ATQ

def countQ := numN Std Finset.univ

theorem count_upper (T : ℝ) (ht : R < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (countQ n : ℝ) ≤ C * T ^ n := by
  obtain ⟨_,u,hu,he⟩ := rate_positive_eigen growth_data
  have hub := (core_growth growth_data R_pos hu he).1
  exact adjoin_growth std_poset core_universal (Finset.subset_univ core)
    (fun _ _ h => h) R_pos ht hub

theorem mass_nonneg (t : ℝ) (n : ℕ) : 0 ≤ mass t n := by
  unfold mass
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

theorem count_graded (n : ℕ) : finrank K (graded hf n) = countQ n := by
  let _ := normWord_finite n
  let _ := Fintype.ofFinite (NormWord n)
  rw [← normal_span,finrank_span_eq_card (normal_li hf n),← Nat.card_eq_fintype_card]
  unfold countQ numN
  exact Nat.card_congr
    { toFun := fun w => ⟨w.val,w.property.1,Finset.subset_univ _,w.property.2⟩
      invFun := fun w => ⟨w.val,w.property.1,w.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hf in
theorem residue_upper (P : Alg K → Prop) (n : ℕ) (hn : 0 < n) :
    residue P n ≤ countQ n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let _ := graded_finite hf (j+1)
  rw [← count_graded hf]
  exact (Nat.sub_le _ _).trans (Submodule.finrank_mono (layer_le hf j))

namespace Representation
variable {hf} {S : Alg K →ₐ[K] Alg K}

theorem stable_count (hf : Model K f) (S : Alg K →ₐ[K] Alg K) (n : ℕ) :
    finrank K (stable hf S n) ≤ countQ n := by
  let _ := graded_finite hf n
  rw [← count_graded hf]
  exact Submodule.finrank_mono (show stable hf S n ≤ graded hf n from inf_le_left)

theorem layer_estimate (hS : Scales hf S) (b : ℕ → ℕ)
    (hb : ∀ n, residue (fun z => S z = z) n ≤ b n)
    (s : ℝ) (n : ℕ) : character hf (n+1) s ≤
      ∑ j ∈ Finset.range (n+1), (countQ (n-j) : ℝ) * b (j+1) *
        Real.exp (width * |s|) ^ (j+1) := by
  let u := Real.exp (width * |s|)
  have hu : 0 ≤ u := (Real.exp_pos _).le
  let W (a : Source hf S n) := u ^ (a.1.val+1)
  have he : character hf (n+1) s ≤ ∑ a, W a :=
    match_bound (lBasis hf n) (generator hf S n) (generator_span hf S n)
      (fun i => tilt s (μ hf n i)) W (fun _ => pow_nonneg hu _) (source_bound hS s n)
  refine he.trans ?_
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun j _ => ?_
  change (∑ _a : NS hf S (n-j.val) × NI S j.val, u^(j.val+1)) ≤
    (countQ (n-j.val) : ℝ) * b (j.val+1) * u^(j.val+1)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,Fintype.card_fin,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (stable_count hf S (n-j.val))) (Nat.cast_le.mpr (hb _))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hu _)

end Representation
end ATQ
