import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Weights

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ABEG

variable (δ : Direction)

def countQ := numN Std Finset.univ

theorem count_upper (T : ℝ) (ht : R < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (countQ n : ℝ) ≤ C * T ^ n := by
  obtain ⟨_,u,hu,he⟩ := rate_positive_eigen growth_data
  have hub := (core_growth growth_data R_pos hu he).1
  exact adjoin_growth std_poset core_universal (Finset.subset_univ core)
    (fun _ _ h => h) R_pos ht hub

theorem mass_nonneg (t : ℝ) (n : ℕ) : 0 ≤ mass δ t n := by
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

theorem character_bound (hf : Model K f) (t : ℝ) (j : ℕ) :
    character δ hf (j+1) t ≤ mass δ t (j+1) := by
  let _ := normWord_finite (j+1)
  let _ := Fintype.ofFinite (NormWord (j+1))
  let B := Pi.basisFun K (Idx K j)
  let v := fun (w : NormWord (j+1)) (i : Idx K j) =>
    coordN hf (j+1) w (basisLetter hf j i)
  have hs : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have he : B a = ∑ w, dualLetter hf j a (valWord hf w.val) • v w := by
      funext i
      have h := congrArg (dualLetter hf j a) (sum_graded hf (basisLetter_graded hf j i))
      simp only [map_sum,map_smul,smul_eq_mul] at h
      rw [basisLetter,dualLetter_mem,Basis.repr_self_apply] at h
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul,v,B,Pi.basisFun_apply,Pi.single_apply]
      simpa only [basisLetter,mul_comm] using h.symm
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine match_bound B v hs (fun i => tilt δ t (μ hf j i))
    (fun w => tilt δ t (weight w.val)) (fun _ => (Real.exp_pos _).le) ?_
  intro i w hn
  rw [show B = Pi.basisFun K (Idx K j) from rfl,Pi.basisFun_repr] at hn
  rw [coordN_weight hf w (basisLetter_part hf j i) hn]

theorem weight_sum (hf : Model K f) (S : Alg K →ₐ[K] Alg K)
    (b : ℕ → ℕ) (hb : ∀ n, residue (fun z => S z = z) n ≤ b n) (s : ℝ) (j : ℕ) :
    ∑ i, survivorWeight δ hf S s j i ≤
      min ((b (j+1) : ℝ) * Real.exp (width δ * |s|) ^ (j+1)) (mass δ s (j+1)) := by
  apply le_min
  · calc
      _ ≤ ∑ _i : NI S j, Real.exp (width δ * |s|) ^ (j+1) :=
        Finset.sum_le_sum fun i _ => mu_bound δ hf s j (selectIndex hf S j i)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb _)) (by positivity)
  · have hi : Function.Injective (selectIndex hf S j) :=
      (exists_survivors hf S j).choose_spec.1
    have h := character_bound δ hf s j
    refine le_trans ?_ h
    change (∑ i, tilt δ s (μ hf j (selectIndex hf S j i))) ≤ ∑ i, tilt δ s (μ hf j i)
    rw [← Finset.sum_image (f := fun i => tilt δ s (μ hf j i)) hi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (Real.exp_pos _).le)

theorem layer_estimate (hS : Scales δ hf S) (b : ℕ → ℕ)
    (hb : ∀ n, residue (fun z => S z = z) n ≤ b n)
    (s : ℝ) (n : ℕ) : character δ hf (n+1) s ≤
      ∑ j ∈ Finset.range (n+1), (countQ (n-j) : ℝ) *
        min ((b (j+1) : ℝ) * Real.exp (width δ * |s|) ^ (j+1)) (mass δ s (j+1)) := by
  let W (a : Source hf S n) := survivorWeight δ hf S s a.1.val a.2.2
  have he : character δ hf (n+1) s ≤ ∑ a, W a :=
    match_bound (lBasis hf n) (generator hf S n) (generator_span hf S n)
      (fun i => tilt δ s (μ hf n i)) W (fun _ => (Real.exp_pos _).le) (source_bound δ hS s n)
  refine he.trans ?_
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun j _ => ?_
  change (∑ a : NS hf S (n-j.val) × NI S j.val, survivorWeight δ hf S s j.val a.2) ≤
    (countQ (n-j.val) : ℝ) *
      min ((b (j.val+1):ℝ) * Real.exp (width δ * |s|) ^ (j.val+1)) (mass δ s (j.val+1))
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_le_mul (Nat.cast_le.mpr (stable_count hf S (n-j.val))) (weight_sum δ hf S b hb s j.val)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)

end Representation
end ABEG
