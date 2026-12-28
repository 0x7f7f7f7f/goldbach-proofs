import Mathlib

/- EDGE-Public IV C3, auxiliary rank one calculation for invariant comparison. -/
namespace GRRankTurns
noncomputable section
open Matrix
abbrev RankOne := SpecialLinearGroup (Fin 2) ℂ

def turnA : RankOne :=
  ⟨!![3/5,-4/5;4/5,3/5], by norm_num [det_fin_two]⟩

def turnB : RankOne :=
  ⟨!![4/5,3/5;-3/5,4/5], by norm_num [det_fin_two]⟩

def stretch : RankOne :=
  ⟨!![3/4,0;0,4/3], by norm_num [det_fin_two]⟩

def upper (x : ℂ) : RankOne :=
  ⟨!![1,x;0,1], by simp [det_fin_two]⟩

theorem upper_factor : turnA * stretch * turnB = upper (-7/12) := by
  apply Subtype.ext
  change (turnA.val * stretch.val) * turnB.val = (upper _).val
  norm_num [turnA,turnB,stretch,upper,Matrix.mul_fin_two]

end
end GRRankTurns

namespace GRRankTurns
noncomputable section
open Matrix

def lower (x : ℂ) : RankOne :=
  ⟨!![1,0;x,1], by simp [det_fin_two]⟩

theorem lower_factor : turnB⁻¹ * stretch * turnA⁻¹ = lower (-7/12) := by
  rw [mul_inv_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change stretch.val = turnB.val * ((lower _).val * turnA.val)
  norm_num [turnA,turnB,stretch,lower,Matrix.mul_fin_two]

theorem turnA_unitary : turnA.val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turnA,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,map_ofNat]

theorem turnB_unitary : turnB.val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turnB,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,map_ofNat]

end
end GRRankTurns

open GRRankTurns
theorem Conjectures.GeneralizedRamanujan.RankOneTurns : (by
  classical
  exact ∀ K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g.val ∈ Matrix.unitaryGroup (Fin 2) ℂ → g ∈ K) → (∀ d : Matrix.SpecialLinearGroup (Fin 2) ℂ, d.val = !![3/4,0;0,4/3] → d ∈ K) → ∃ u ∈ K, ∃ v ∈ K, u.val = !![1,-7/12;0,1] ∧ v.val = !![1,0;-7/12,1]) := by
  intro K h hd
  have ha := h _ turnA_unitary
  have hb := h _ turnB_unitary
  have hs := hd stretch rfl
  refine ⟨upper (-7/12),?_,lower (-7/12),?_,rfl,rfl⟩
  · rw [← upper_factor]
    exact K.mul_mem (K.mul_mem ha hs) hb
  · rw [← lower_factor]
    exact K.mul_mem (K.mul_mem (K.inv_mem hb) hs) (K.inv_mem ha)
