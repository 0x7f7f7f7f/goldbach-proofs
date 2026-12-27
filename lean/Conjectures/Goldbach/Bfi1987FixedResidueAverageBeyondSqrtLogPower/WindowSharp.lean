import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowProduct
-- SPDX-License-Identifier: Apache-2.0

/- Completion in the second factor costs one logarithm, including
intervals whose endpoints are chosen independently in every row. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Arc
open scoped BigOperators Classical

variable {A B : ℕ} {δ : ℝ} {f : ℕ → ℂ}

lemma ProductTest.total (ht : ProductTest A B f δ) (ha : 0 < A) (hb : 0 < B)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1) :
    ∑ a ∈ Ico A (2*A), ‖∑ b ∈ range B, β b * f (a*b)‖ ≤ 2*A*B*δ := by
  have hs : (range (2*A)).filter (mark A) = Ico A (2*A) := by
    ext a
    simp only [mem_filter,mem_range,mark,mem_Ico]
    omega
  have h := ht β hβ
  rw [meanA,expect_eq_sum_div_card,← sum_filter,hs,card_range] at h
  simp only [expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast,← sum_div] at h
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  push_cast at h
  exact h.trans_eq (by ring)

lemma short_transform [NeZero B] (F : ℕ → ℂ) (u v : ℕ) (hv : v ≤ B) :
    (∑ b ∈ Ico u v, F b) =
    ∑ k : ZMod B, coef (u:ZMod B) (v-u) k * ∑ b ∈ range B, mode k b * F b := by
  calc
    _ = ∑ j ∈ range (v-u), F (u+j) := by
      symm
      refine sum_nbij' (u+·) (·-u) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb; have := mem_range.mp hb; exact mem_Ico.mpr ⟨by omega,by omega⟩
      · intro b hb; have := mem_Ico.mp hb; exact mem_range.mpr (by omega)
      · intro b _; omega
      · intro b hb; have := mem_Ico.mp hb; omega
    _ = ∑ b ∈ range B, Sampling.Arc.count (u:ZMod B) (v-u) b * F b := by
      simp only [Sampling.Arc.count,sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have hlt : u+j < B := by omega
      rw [sum_eq_single_of_mem (u+j) (mem_range.mpr hlt)]
      · simp
      intro b hb hne
      refine ite_eq_right ?_
      intro he
      rw [← Nat.cast_add] at he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_natCast_of_lt (mem_range.mp hb)] at hh
      exact hne hh.symm
    _ = _ := by
      simp_rw [inversion,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by simp only [mul_sum,mul_assoc]

lemma ProductTest.intervals (ht : ProductTest A B f δ) (ha : 0 < A) (hb : 0 < B)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1)
    (u v : ℕ → ℕ) (hv : ∀ a ∈ Ico A (2*A), v a ≤ B) :
    ∑ a ∈ Ico A (2*A), ‖∑ b ∈ Ico (u a) (v a), β b * f (a*b)‖ ≤ fee B * (2*A*B*δ) := by
  letI : NeZero B := ⟨hb.ne'⟩
  let w := fun k : ZMod B => fun b : ℕ => mode k b * β b
  have hw (k) (b) : ‖w k b‖ ≤ 1 := by rw [show w k b = _ from rfl]; exact bound_mul (mode_norm k b).le (hβ b)
  have hδ := (meanA_nonneg (A:=A)
    (fun a => norm_nonneg (𝔼 b ∈ range B, β b * f (a*b)))).trans (ht _ hβ)
  calc
    _ ≤ ∑ a ∈ Ico A (2*A), ∑ k : ZMod B, FreeNumerator.Cut.weight k *
        ‖∑ b ∈ range B, w k b * f (a*b)‖ := by
      refine sum_le_sum fun a ha' => ?_
      rw [short_transform _ _ _ (hv a ha')]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => ?_))
      simp only [norm_mul, w, mul_assoc]
      exact mul_le_mul_of_nonneg_right (coef_le _ ((Nat.sub_le _ _).trans (hv a ha')) _) (norm_nonneg _)
    _ ≤ ∑ k : ZMod B, FreeNumerator.Cut.weight k * (2*A*B*δ) := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ht.total ha hb (hw k)) (FreeNumerator.Cut.weight_pos k).le
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (FreeNumerator.Cut.weight_sum B) (by positivity)

lemma ProductTest.weighted (ht : ProductTest A B f δ) (ha : 0 < A) (hb : 0 < B)
    {α β : ℕ → ℂ} {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hα : ∀ a ∈ Ico A (2*A), ‖α a‖ ≤ U)
    (hβ : ∀ b, ‖β b‖ ≤ V)
    (u v : ℕ → ℕ) (hv : ∀ a ∈ Ico A (2*A), v a ≤ B) :
    ‖∑ a ∈ Ico A (2*A), ∑ b ∈ Ico (u a) (v a), α a * β b * f (a*b)‖ ≤
      U * V * (fee B * (2*A*B*δ)) := by
  let w := fun b => β b/(V:ℂ)
  have hw (b : ℕ) : ‖w b‖ ≤ 1 := by
    rw [show w b = _ from rfl, norm_div,Complex.norm_of_nonneg hV.le,div_le_one hV]
    exact hβ _
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.intervals ha hb hw u v hv) (mul_pos hU hV).le)
  rw [mul_sum]
  refine sum_le_sum fun a h => ?_
  have he (b : ℕ) : α a * β b * f (a*b) = (α a * (V:ℂ)) * (w b * f (a*b)) := by
    unfold w
    have hne : (V:ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    field_simp
  simp_rw [he,← mul_sum]
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hV.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hα a h) hV.le) (norm_nonneg _)

end Conjectures.Goldbach.Maynard11over21.Single
