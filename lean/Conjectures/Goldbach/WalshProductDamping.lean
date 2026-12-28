import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

section
namespace DigitSieve
open Finset
noncomputable section

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def LocalDegree (S : Finset ι) (d : ℕ) (F : Ω → ℂ) (z : ι → Ω → ℂ) : Prop :=
  ∀ T ⊆ S, d < T.card → ∑ x, F x * ∏ i ∈ T, z i x = 0

theorem damped_product (S : Finset ι) (d : ℕ) (F : Ω → ℂ)
    (z : ι → Ω → ℂ) (b c : ι → ℂ) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hz : ∀ i ∈ S, ∀ x, ‖z i x‖ ≤ 1) (hd : LocalDegree S d F z) :
    a ^ d * ‖∑ x, F x * ∏ i ∈ S, (b i * z i x + c i)‖ ≤
      (∏ i ∈ S, (a * ‖b i‖ + ‖c i‖)) * ∑ x, ‖F x‖ := by
  let coeff (T : Finset ι) := (∏ i ∈ T, b i) * ∏ i ∈ S \ T, c i
  let W (T : Finset ι) := ∑ x, F x * ∏ i ∈ T, z i x
  have expand : (∑ x, F x * ∏ i ∈ S, (b i * z i x + c i)) =
      ∑ T ∈ S.powerset, coeff T * W T := by
    simp only [prod_add, mul_sum, prod_mul_distrib, coeff, W]
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    apply sum_congr rfl
    intro x _
    ring
  rw [expand, prod_add, sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ a ^ d)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  have sub := mem_powerset.mp hT
  by_cases h : T.card ≤ d
  · have hW : ‖W T‖ ≤ ∑ x, ‖F x‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro x _
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun i hi => hz i (sub hi) x))
    rw [norm_mul, prod_mul_distrib, prod_const]
    have hC : ‖coeff T‖ = (∏ i ∈ T, ‖b i‖) * ∏ i ∈ S \ T, ‖c i‖ := by
      simp only [coeff, norm_mul, norm_prod]
    rw [hC, mul_assoc (a ^ T.card), mul_assoc (a ^ T.card)]
    exact mul_le_mul (pow_le_pow_of_le_one ha.le ha' h)
      (mul_le_mul_of_nonneg_left hW (hC ▸ norm_nonneg _)) (by positivity) (by positivity)
  · have hz' : W T = 0 := hd T sub (Nat.lt_of_not_ge h)
    rw [hz', mul_zero, norm_zero, mul_zero]
    positivity

def toggle (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def bitSign (i : ι) (x : ι → Bool) : ℂ := if x i then -1 else 1

def mono (T : Finset ι) (x : ι → Bool) : ℂ := ∏ i ∈ T, bitSign i x

theorem toggle_mono (T : Finset ι) (i : ι) (x : ι → Bool) :
    mono T (toggle i x) = if i ∈ T then -mono T x else mono T x := by
  have same (j : ι) (hj : j ≠ i) : bitSign j (toggle i x) = bitSign j x := by
    simp [bitSign, toggle, hj]
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, mono, mono, ← mul_prod_erase _ _ hi, ← mul_prod_erase T _ hi]
    have he : (∏ j ∈ T.erase i, bitSign j (toggle i x)) =
        ∏ j ∈ T.erase i, bitSign j x :=
      prod_congr rfl fun j hj => same j (mem_erase.mp hj).1
    have hneg : bitSign i (toggle i x) = -bitSign i x := by
      cases hx : x i <;> simp [bitSign, toggle, hx]
    rw [he, hneg, neg_mul]
  · rw [ite_eq_right hi]
    exact prod_congr rfl fun j hj => same j (fun h => hi (h ▸ hj))

variable [Fintype ι]

theorem degree_after_outside (S : Finset ι) (d : ℕ) (A : Finset (Finset ι))
    (u : Finset ι → ℂ) (outside : (ι → Bool) → ℂ)
    (hout : ∀ i ∈ S, ∀ x, outside (toggle i x) = outside x)
    (hA : ∀ R ∈ A, R.card ≤ d) :
    LocalDegree S d (fun x => (∑ R ∈ A, u R * mono R x) * outside x) bitSign := by
  intro T sub hT
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro R hR
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card ((hA R hR).trans_lt hT)
  let f (x : ι → Bool) := u R * mono R x * outside x * mono T x
  change ∑ x, f x = 0
  have neg (x : ι → Bool) : f (toggle i x) = -f x := by
    dsimp [f]
    rw [toggle_mono, ite_eq_right hn, hout i (sub hi), toggle_mono, ite_eq_left hi, mul_neg]
  have he := (toggle i).sum_comp f
  simp only [neg, sum_neg_distrib] at he
  exact neg_eq_self.mp he

theorem transition_bound (S : Finset ι) (d : ℕ) (A : Finset (Finset ι))
    (u : Finset ι → ℂ) (outside : (ι → Bool) → ℂ) (b c : ι → ℂ)
    (hout : ∀ i ∈ S, ∀ x, outside (toggle i x) = outside x)
    (hunit : ∀ x, ‖outside x‖ ≤ 1)
    (hA : ∀ R ∈ A, R.card ≤ d)
    (hb : ∀ i ∈ S, ‖b i‖ ≤ 1) (hc : ∀ i ∈ S, ‖c i‖ ≤ 3 / 4) :
    (1/8 : ℝ) ^ d * ‖∑ x, (∑ R ∈ A, u R * mono R x) * outside x *
      ∏ i ∈ S, (b i * bitSign i x + c i)‖ ≤
      (7/8 : ℝ) ^ S.card * ∑ x, ‖∑ R ∈ A, u R * mono R x‖ := by
  have hsign (i : ι) (_ : i ∈ S) (x : ι → Bool) : ‖bitSign i x‖ ≤ 1 := by
    simp only [bitSign]; split <;> simp
  refine (damped_product S d _ bitSign b c (1/8) (by norm_num) (by norm_num)
    hsign (degree_after_outside S d A u outside hout hA)).trans ?_
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [← prod_const]
    exact prod_le_prod₀ (by intros; positivity) (by
      intro i hi; linarith [hb i hi, hc i hi])
  · apply sum_le_sum
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hunit x)

theorem phase_gain (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (h : x^2+y^2=1) :
    (1/8)*y+x ≤ 4/5 := by
  have he : 2*(8*x+y)^2 + (y-x)*(79*y+47*x) = 81 := by
    nlinarith only [h]
  have hy := hx.trans hxy
  have hp := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 79*y+47*x by positivity)
  nlinarith only [he, hp, sq_nonneg (8*x+y-32/5)]

theorem transition_strong (S : Finset ι) (d : ℕ) (A : Finset (Finset ι))
    (u : Finset ι → ℂ) (outside : (ι → Bool) → ℂ) (b c : ι → ℂ)
    (hout : ∀ i ∈ S, ∀ x, outside (toggle i x) = outside x)
    (hunit : ∀ x, ‖outside x‖ ≤ 1)
    (hA : ∀ R ∈ A, R.card ≤ d)
    (hle : ∀ i ∈ S, ‖c i‖ ≤ ‖b i‖) (hsq : ∀ i ∈ S, ‖c i‖^2 + ‖b i‖^2 = 1) :
    (1/8 : ℝ) ^ d * ‖∑ x, (∑ R ∈ A, u R * mono R x) * outside x *
      ∏ i ∈ S, (b i * bitSign i x + c i)‖ ≤
      (4/5 : ℝ) ^ S.card * ∑ x, ‖∑ R ∈ A, u R * mono R x‖ := by
  have hsign (i : ι) (_ : i ∈ S) (x : ι → Bool) : ‖bitSign i x‖ ≤ 1 := by
    simp only [bitSign]; split <;> simp
  refine (damped_product S d _ bitSign b c (1/8) (by norm_num) (by norm_num)
    hsign (degree_after_outside S d A u outside hout hA)).trans ?_
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [← prod_const]
    exact prod_le_prod₀ (by intros; positivity)
      (fun i hi => phase_gain _ _ (norm_nonneg _) (hle i hi) (hsq i hi))
  · apply sum_le_sum
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hunit x)

end
end DigitSieve
end

theorem Conjectures.Goldbach.WalshProductDamping :
  (by
  classical
  exact ∀ (I : Type) [DecidableEq I] [Fintype I] (S : Finset I) (d : ℕ) (A : Finset (Finset I))
    (u : Finset I → ℂ) (f : (I → Bool) → ℂ) (b c : I → ℂ),
    let z := fun (i : I) (x : I → Bool) => if x i then (-1:ℂ) else 1
    let P := fun x => ∑ R ∈ A, u R * ∏ i ∈ R, z i x
    (∀ i ∈ S, ∀ x, f (fun j => if j = i then !x j else x j) = f x) →
    (∀ x, ‖f x‖ ≤ 1) → (∀ R ∈ A, R.card ≤ d) →
    (∀ i ∈ S, ‖c i‖ ≤ ‖b i‖) → (∀ i ∈ S, ‖c i‖^2 + ‖b i‖^2 = 1) →
    (1/8 : ℝ) ^ d * ‖∑ x, P x * f x * ∏ i ∈ S, (b i * z i x + c i)‖ ≤
      (4/5 : ℝ) ^ S.card * ∑ x, ‖P x‖) := by
  intro I _ _ S d A u f b c
  exact DigitSieve.transition_strong S d A u f b c
