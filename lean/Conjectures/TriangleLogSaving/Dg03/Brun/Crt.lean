import Conjectures.TriangleLogSaving.Dg03.Defs
import Mathlib.Data.ZMod.Basic

namespace Dg03.Brun
noncomputable section
open Finset

def roots (C : Finset ℤ) (p : ℕ) : Finset (ZMod p) := C.image fun x : ℤ => (x : ZMod p)

def hit (C : Finset ℤ) (x : ℤ) (p : ℕ) : ℝ :=
  if (x : ZMod p) ∈ roots C p then 1 else 0

def density (C : Finset ℤ) (p : ℕ) : ℝ := ((roots C p).card : ℝ) / p

lemma hit_mem (C : Finset ℤ) (x : ℤ) (p : ℕ) :
    0 ≤ hit C x p ∧ hit C x p ≤ 1 := by
  unfold hit
  split <;> simp

lemma density_mem (C : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    0 ≤ density C p ∧ density C p ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := (roots C p).card_le_univ
  rw [ZMod.card] at h
  exact ⟨by unfold density; positivity,
    (div_le_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr (by exact_mod_cast h)⟩

lemma primes_prod_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {n : ℕ} (h : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  exact fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)

lemma sum_block (C : Finset ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : ℤ) :
    (∑ x ∈ Ico a (a + ((∏ p ∈ S, p : ℕ) : ℤ)), ∏ p ∈ S, hit C x p) =
      ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, density C p := by
  let m := ∏ p ∈ S, p
  let J := Ico a (a + (m : ℤ))
  have hne (p : S) : NeZero p.val := ⟨(hS p p.property).ne_zero⟩
  let g : J → ∀ p : S, ZMod p.val := fun x p => (x.val : ZMod p.val)
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y hxy
      have hd : (m : ℤ) ∣ x.val - y.val := by
        rw [Int.natCast_dvd]
        apply primes_prod_dvd hS
        intro p hp
        rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
        exact sub_eq_zero.mpr (congrFun hxy ⟨p,hp⟩)
      have hx := mem_Ico.mp x.property
      have hy := mem_Ico.mp y.property
      exact Subtype.ext (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)))
    · rw [Fintype.card_pi, Fintype.card_coe]
      simp only [J, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, ZMod.card]
      exact (prod_coe_sort S (fun i => i)).symm
  let f : ∀ p : S, ZMod p.val → ℝ :=
    fun p r => if r ∈ roots C p then 1 else 0
  have hf (p : S) : (∑ r, f p r) = ((roots C p).card : ℝ) := by
    simp [f, Finset.sum_ite_mem]
  calc
    _ = ∑ x : J, ∏ p ∈ S, hit C x p := (sum_coe_sort J _).symm
    _ = ∑ y : (∀ p : S, ZMod p.val), ∏ p : S, f p (y p) := by
      apply Fintype.sum_bijective g hg
      intro x
      exact (prod_coe_sort S (hit C x)).symm
    _ = ∏ p : S, ∑ r, f p r := (Fintype.prod_sum f).symm
    _ = ∏ p ∈ S, ((roots C p).card : ℝ) := by
      simp only [hf]
      exact prod_coe_sort S (fun p => ((roots C p).card : ℝ))
    _ = _ := by
      rw [Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      exact (mul_div_cancel₀ _ (by exact_mod_cast (hS p hp).ne_zero : (p:ℝ) ≠ 0)).symm

lemma crt_error (C : Finset ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : ℤ) (n : ℕ) :
    |(∑ x ∈ Ico a (a + n), ∏ p ∈ S, hit C x p) -
      (n : ℝ) * ∏ p ∈ S, density C p| ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos fun p hp => (hS p hp).pos
  let F := fun x : ℤ => ∏ p ∈ S, hit C x p
  let d := ∏ p ∈ S, density C p
  change |(∑ x ∈ Ico a (a + n), F x) - (n : ℝ) * d| ≤ (m : ℝ)
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hnm : n < m
    · have h₁ : 0 ≤ ∑ x ∈ Ico a (a + n), F x :=
        sum_nonneg fun x _ => prod_nonneg fun p _ => (hit_mem C x p).1
      have h₂ : (∑ x ∈ Ico a (a + n), F x) ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ _x ∈ Ico a (a + n), (1 : ℝ) :=
            sum_le_sum fun x _ => prod_le_one₀ (fun p _ => (hit_mem C x p).1)
              (fun p _ => (hit_mem C x p).2)
          _ = _ := by simp
      have h₃ : 0 ≤ d := prod_nonneg fun p hp => (density_mem C (hS p hp)).1
      have h₄ : d ≤ 1 := prod_le_one₀ (fun p hp => (density_mem C (hS p hp)).1)
          (fun p hp => (density_mem C (hS p hp)).2)
      have h₅ : (n : ℝ) < m := by exact_mod_cast hnm
      rw [abs_le]
      constructor <;> nlinarith only [h₁,h₂,h₃,h₄,h₅,Nat.cast_nonneg (α := ℝ) n]
    · have hmn := le_of_not_gt hnm
      have h₁ : a ≤ a + (m : ℤ) := by omega
      have h₂ : a + (m : ℤ) ≤ a + n := by omega
      rw [← Ico_union_Ico_eq_Ico h₁ h₂, sum_union (Ico_disjoint_Ico_consecutive ..)]
      have h₃ : (∑ x ∈ Ico a (a + m), F x) = (m : ℝ) * d := sum_block C S hS a
      have h₄ := ih (n - m) (by omega) (a + m)
      rw [show a + (m : ℤ) + ((n - m : ℕ) : ℤ) = a + n by omega, Nat.cast_sub hmn] at h₄
      rw [h₃, show (m : ℝ) * d + (∑ x ∈ Ico (a + m) (a + n), F x) - n * d =
          (∑ x ∈ Ico (a + m) (a + n), F x) - (n - (m : ℝ)) * d by ring]
      exact h₄

end
end Dg03.Brun
