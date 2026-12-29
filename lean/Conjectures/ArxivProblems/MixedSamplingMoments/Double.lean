import Mathlib

open Finset

namespace MixS

theorem double {I : Type} (s : Finset I) (x : I → ℝ) (j : ℕ) :
    (∑ i ∈ s, x i) * (∑ T ∈ s.powersetCard j, ∏ i ∈ T, x i) -
      (∑ T ∈ s.powersetCard j, (∏ i ∈ T, x i) * (∑ i ∈ T, x i)) =
    ((j:ℝ)+1) * ∑ T ∈ s.powersetCard (j+1), ∏ i ∈ T, x i
    := by
  classical
  calc
    _ = ∑ T ∈ s.powersetCard j, ∑ i ∈ s \ T, x i * ∏ k ∈ T, x k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub (mem_powersetCard.mp hT).1,
        sub_mul, mul_comm (∑ i ∈ T, x i)]
    _ = ∑ T ∈ s.powersetCard (j+1), ∑ _i ∈ T, ∏ k ∈ T, x k := by
      rw [Finset.sum_sigma' (σ := fun _ => I), Finset.sum_sigma' (σ := fun _ => I)]
      refine Finset.sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
        (fun a _ => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨Finset.insert_subset h.2.1 h.1.1,
          (card_insert_of_notMem h.2.2).trans (congrArg Nat.succ h.1.2)⟩, mem_insert_self _ _⟩
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩,
          h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_sdiff] at h
        simp only [Finset.erase_insert h.2.2]
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma] at h
        simp only [Finset.insert_erase h.2]
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_sdiff] at h
        exact (Finset.prod_insert h.2.2).symm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.sum_const, (mem_powersetCard.mp hT).2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end MixS
