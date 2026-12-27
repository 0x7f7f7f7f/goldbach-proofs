import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveModel
-- SPDX-License-Identifier: Apache-2.0

/- At a reduced rational point, complete periods of each divisor
indicator give its exact expected contribution. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.Arc RML.ExpSum.Weil
open scoped BigOperators Classical

def rphase (q : ℕ) (a : ℤ) (n : ℕ) := addPhase (a * (n:ℝ) / q)

lemma phase_cast {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ) :
    rphase q a n = ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) := by
  rw [show (a:ZMod q)*n = ((a*n:ℤ) : ZMod q) by simp, ZMod.stdAddChar_coe,rphase,addPhase]
  congr 1
  push_cast
  ring

lemma zmod_product_zero {q d : ℕ} {a : ℤ} (ha : a.natAbs.Coprime q) :
    (a:ZMod q)*d = 0 ↔ q ∣ d := by
  rw [show (a:ZMod q)*d = ((a*d:ℤ) : ZMod q) by simp,
    ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast]
  exact ⟨ha.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

lemma floor_ratio (y : ℕ) {d : ℕ} (hd : 0 < d) :
    ‖((y/d:ℕ):ℂ) - (y:ℂ)/d‖ ≤ 1 := by
  have hl : ((y/d:ℕ):ℝ)*d ≤ y := by exact_mod_cast Nat.div_mul_le_self y d
  have hh : (y:ℝ) ≤ (↑(y/d:ℕ)+1:ℝ)*d := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (show y/d < y/d+1 by omega)).le
  have he : ((y/d:ℕ):ℂ) - (y:ℂ)/d = (((y/d:ℕ):ℝ) - (y:ℝ)/d : ℝ) := by push_cast;rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  have h₁ := (le_div_iff₀ (by positivity)).mpr hl
  have h₂ := (div_le_iff₀ (by positivity)).mpr hh
  constructor <;> linarith

lemma single_period {q d : ℕ} {a : ℤ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hd : 0 < d) (y : ℕ) :
    ‖(∑ n ∈ Icc 1 y with d ∣ n, rphase q a n) - (if q ∣ d then (y:ℂ)/d else 0)‖ ≤ q := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [multiple_sum hd one_pos,show lower 1 d = 1 by simp [lower]]
  let k : ZMod q := (a:ZMod q)*d
  have he (b : ℕ) : rphase q a (d*b) = ZMod.stdAddChar (k*(b:ZMod q)) := by
    rw [phase_cast,Nat.cast_mul,← mul_assoc]
  simp_rw [he]
  by_cases hc : q ∣ d
  · have hk : k = 0 := (zmod_product_zero ha).mpr hc
    simp only [hk,zero_mul,AddChar.map_zero_eq_one,ite_eq_left hc,sum_const,
      Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    exact (floor_ratio _ hd).trans (by exact_mod_cast hq)
  have hk : k ≠ 0 := (zmod_product_zero ha).not.mpr hc
  rw [ite_eq_right hc,sub_zero]
  have hx : (∑ b ∈ Icc 1 (y/d), ZMod.stdAddChar (k*(b:ZMod q))) =
      intervalCharacterKernel q k 1 (y/d) := by
    symm
    refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi;have := mem_range.mp hi;exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro b hb;have := mem_Icc.mp hb;exact mem_range.mpr (by omega)
    · intro i _;omega
    · intro b hb;have := mem_Icc.mp hb;omega
    · intro i _;rw [Nat.cast_add,Nat.cast_one,add_comm]
  rw [hx]
  apply (intervalCharacterKernel_norm_le hk 1 _).trans
  have h₁ : (1:ℝ) ≤ zmodFrequencyDistance k := by exact_mod_cast zmodFrequencyDistance_pos hk
  exact div_le_self (by positivity) (by linarith)

lemma expand_model {n : ℕ} (hn : 0 < n) (D : ℕ) :
    model D n = ∑ d ∈ Icc 1 D, if d ∣ n then sieveC D d else 0 := by
  rw [model,divWeight,← sum_filter]
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩) ?_
  intro d hd hnot
  exact sieveC_zero (lt_of_not_ge (fun h => hnot (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,h⟩,(Nat.mem_divisors.mp hd).1⟩)))

lemma expand_model_sum (D y : ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 y, model D n * g n) =
    ∑ d ∈ Icc 1 D, sieveC D d * ∑ n ∈ Icc 1 y with d ∣ n, g n := by
  rw [sum_congr rfl (fun n hn => congrArg (· * g n) (expand_model (mem_Icc.mp hn).1 D))]
  simp only [sum_mul,ite_mul,zero_mul,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

lemma model_period {q D : ℕ} {a : ℤ} {W : ℝ} (hq : 0 < q) (hD : q ≤ D)
    (ha : a.natAbs.Coprime q) (hw : ∀ d, ‖sieveC D d‖ ≤ W) (y : ℕ) :
    ‖(∑ n ∈ Icc 1 y, model D n * rphase q a n) - massQ q * (y:ℂ)‖ ≤ D * (W * q) := by
  rw [expand_model_sum,← sieveC_period hq hD,sum_filter,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d ∈ Icc 1 D, ‖sieveC D d *
      (∑ n ∈ Icc 1 y with d ∣ n, rphase q a n) -
      (if q ∣ d then sieveC D d / (d:ℂ) else 0) * y‖ ≤ W * q := by
    intro d hd
    have he : (if q ∣ d then sieveC D d / (d:ℂ) else 0) * y =
        sieveC D d * (if q ∣ d then (y:ℂ)/d else 0) := by split <;> ring
    rw [he,← mul_sub,norm_mul]
    exact mul_le_mul (hw d) (single_period hq ha (mem_Icc.mp hd).1 y)
      (norm_nonneg _) ((norm_nonneg _).trans (hw d))
  simpa only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using sum_le_sum h1

end Conjectures.Goldbach.Maynard11over21.Single
