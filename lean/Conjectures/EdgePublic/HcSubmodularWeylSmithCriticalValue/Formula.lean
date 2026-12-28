import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Weyl

theorem number {I:Type} [Fintype I] [Nonempty I]
    (c:ℝ) (r p:ℕ) (hp:p.Prime) (e:Fin r → ℕ)
    (hb:∃ C:ℝ, ∀ n:ℕ, |((∑ j, (n - 1) / p^(e j) : ℕ):ℝ) -
      c * (Fintype.card I:ℝ) * n| ≤ C) :
    c = (∑ j, 1 / (p:ℝ)^(e j)) / Fintype.card I := by
  obtain ⟨C,h⟩ := hb
  let L := ∏ j, p^(e j)
  have hl : 0 < L := Finset.prod_pos fun _ _ => pow_pos hp.pos _
  let D := c * (Fintype.card I:ℝ)
  let S := ∑ j, 1 / (p:ℝ)^(e j)
  have he (k:ℕ) : ((∑ j, (k*L+1-1) / p^(e j) : ℕ):ℝ) = (k:ℝ)*L*S := by
    unfold S
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hd : p^(e i) ∣ k * L := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => p^(e j)) hi) k
    rw [Nat.add_sub_cancel,Nat.cast_div hd (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero) : (↑(p ^ e i):ℝ) ≠ 0),Nat.cast_mul,Nat.cast_pow,
      ← mul_div_assoc, mul_one]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2
  change D = S
  by_contra hn
  have hpos : 0 < |(L:ℝ) * (S-D)| := abs_pos.mpr (mul_ne_zero
    (Nat.cast_ne_zero.mpr hl.ne') (sub_ne_zero.mpr (Ne.symm hn)))
  obtain ⟨k,hk⟩ := exists_nat_gt ((C + |D|) / |(L:ℝ)*(S-D)|)
  have hk' := (div_lt_iff₀ hpos).mp hk
  have hb := h (k*L+1)
  rw [he, Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hb
  change |(k:ℝ)*L*S - D * (k*L+1)| ≤ C at hb
  apply hk'.not_ge
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k), ← abs_mul,
    show (k:ℝ) * (L*(S-D)) = (k*L*S - D * (k*L+1)) + D by ring]
  exact (abs_add_le _ _).trans (add_le_add_left hb _)
end Weyl
