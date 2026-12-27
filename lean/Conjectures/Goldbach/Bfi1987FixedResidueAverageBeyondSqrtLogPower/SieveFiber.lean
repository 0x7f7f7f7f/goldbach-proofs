import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveGRH
-- SPDX-License-Identifier: Apache-2.0

/- Dilation by one fixed cofactor b. An interval in the cofactor's
complement scales linearly, with a loss of at most one at a cutoff. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def onMultiples (b n : ℕ) := if b ∣ n then mang (n/b) else 0
def residue (D b n : ℕ) := onMultiples b n - (b:ℂ)⁻¹ * model D n
def rowError (C W : ℝ) (D H : ℕ) := apError C D H + 1 + D * (W * D)

lemma multiple_phase {b : ℕ} (hb : 0 < b) (a : ℤ) (q y : ℕ) :
    (∑ n ∈ Icc 1 y, onMultiples b n * rphase q a n) =
      ∑ m ∈ Icc 1 (y/b), mang m * rphase q (a*b) m := by
  simp only [onMultiples,ite_mul,zero_mul,← sum_filter]
  rw [multiple_sum hb one_pos,show lower 1 b = 1 by simp [lower]]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.mul_div_cancel_left _ hb,rphase,rphase,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_assoc (a:ℝ)]

lemma rowError_nonneg {C W : ℝ} (hc : LambdaAP C) (hw : 0 ≤ W) (D H : ℕ) :
    0 ≤ rowError C W D H := by
  have h1 := zero_lt_one.trans_le (apError_one hc.pos D H)
  unfold rowError
  positivity

lemma row_period {q D b y H : ℕ} {a : ℤ} {C W : ℝ}
    (hc : LambdaAP C) (hq : 0 < q) (hd : q ≤ D) (ha : a.natAbs.Coprime q)
    (hb : 0 < b) (hbq : b.Coprime q) (hy : y ≤ b*H)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) :
    ‖∑ n ∈ Icc 1 y, residue D b n * rphase q a n‖ ≤ rowError C W D H := by
  let F := ∑ n ∈ Icc 1 (y/b), mang n * rphase q (a*b) n
  let G := ∑ n ∈ Icc 1 y, model D n * rphase q a n
  have h₁ : ‖F - massQ q * (↑(y/b:ℕ):ℂ)‖ ≤ apError C D H := by
    have hyb : y/b ≤ H := Nat.div_le_of_le_mul hy
    exact hc.bound hq hd hyb (by rw [Int.natAbs_mul,Int.natAbs_natCast];exact ha.mul_left hbq)
  have h₂ : ‖massQ q * ((↑(y/b:ℕ):ℂ) - (y:ℂ)/b)‖ ≤ 1 :=
    OGPLongProof.High.bound_mul (massQ_le hq) (floor_ratio y hb)
  have h₃ : ‖(b:ℂ)⁻¹ * (G - massQ q*(y:ℂ))‖ ≤ D*(W*D) := by
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hW := (norm_nonneg _).trans (hw 1)
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
    apply (model_period hq hd ha hw y).trans
    gcongr
  simp only [residue,sub_mul,mul_assoc,sum_sub_distrib]
  rw [multiple_phase hb,← mul_sum]
  change ‖F - (b:ℂ)⁻¹ * G‖ ≤ _
  rw [show F - (b:ℂ)⁻¹ * G = (F - massQ q * (↑(y/b:ℕ):ℂ)) +
      massQ q * ((↑(y/b:ℕ):ℂ) - (y:ℂ)/b) - (b:ℂ)⁻¹ * (G - massQ q*(y:ℂ)) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

lemma split_interval {l h : ℕ} (hl : 0 < l) (hlh : l ≤ h) (f : ℕ → ℂ) :
    (∑ n ∈ Icc l h, f n) = (∑ n ∈ Icc 1 h, f n) - ∑ n ∈ Icc 1 (l-1), f n := by
  have he : Icc l h = Icc 1 h \ Icc 1 (l-1) := by
    ext n; simp only [mem_sdiff,mem_Icc]; omega
  rw [he,sum_sdiff_eq_sub (Icc_subset_Icc_right (by omega))]

lemma row_interval {q D b l h H : ℕ} {a : ℤ} {C W : ℝ}
    (hc : LambdaAP C) (hq : 0 < q) (hd : q ≤ D) (ha : a.natAbs.Coprime q)
    (hb : 0 < b) (hbq : b.Coprime q) (hl : 0 < l) (hh : h ≤ b*H)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) :
    ‖∑ n ∈ Icc l h, residue D b n * rphase q a n‖ ≤ 2 * rowError C W D H := by
  by_cases hle : l ≤ h
  · rw [split_interval hl hle, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (row_period hc hq hd ha hb hbq hh hw)
      (row_period hc hq hd ha hb hbq (by omega) hw))
  rw [Icc_eq_empty_of_lt (by omega),sum_empty,norm_zero]
  exact mul_nonneg (by norm_num) (rowError_nonneg hc ((norm_nonneg _).trans (hw 1)) _ _)

end Conjectures.Goldbach.Maynard11over21.Single
