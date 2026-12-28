import Mathlib

namespace OptDesc

theorem den : (∀ (r:ℕ) (η:Fin r → ℚ),∃ (d:ℕ) (z:Fin r → ℤ),0<d ∧
 (∀ i,(d:ℚ)*η i=(z i:ℚ)) ∧
 ∀ a:Fin r → ℤ,(0<∑ i,(a i:ℚ)*η i ↔ 0<∑ i,a i*z i)) := by
  intro r η
  let d := ∏ i, (η i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (η i).den_pos
  have ha : ∀ i, ∃ z : ℤ, (d : ℚ) * η i = (z : ℚ) := by
    intro i
    have hdiv : (η i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j => (η j).den) (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨(m : ℤ) * (η i).num, ?_⟩
    rw [hm, Nat.cast_mul, mul_comm ((η i).den : ℚ) (m : ℚ), mul_assoc, Int.cast_mul, Int.cast_natCast]
    congr 1
    rw [mul_comm]
    exact (eq_div_iff (by exact_mod_cast (η i).den_ne_zero)).mp (Rat.num_div_den _).symm
  choose z hz using ha
  refine ⟨d, z, hd, hz, fun a => ?_⟩
  have H : (d : ℚ) * (∑ i, (a i : ℚ) * η i) = ((∑ i, a i * z i : ℤ) : ℚ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, hz, Int.cast_mul]
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  rw [← mul_pos_iff_of_pos_left hp, H, Int.cast_pos]

end OptDesc
