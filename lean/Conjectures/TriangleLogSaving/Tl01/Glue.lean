import Conjectures.TriangleLogSaving.Tl01.Gauge
import Conjectures.TriangleLogSaving.Tl01.Contradiction
import Conjectures.TriangleLogSaving.Tl01.Local
namespace TLS01

set_option maxHeartbeats 400000 in
theorem obstruction (m : ℕ) (hm : 5 ≤ m) (ho : m % 2 = 1) (H : ℕ → ℕ → ℂ)
    (h : ∀ i ∈ Finset.range (m+1), ∀ j ∈ Finset.range (m+1), i ≠ j →
      H j i = star (H i j) ∧ ‖H i j‖ = 1) :
    ∃ i ∈ Finset.range (m+1), ∃ j ∈ Finset.range (m+1), ∃ k ∈ Finset.range (m+1),
      i < j ∧ j < k ∧ 1/100 ≤ |(H i j * H j k * H k i).re - chart m i j k| := by
  by_contra! hn
  obtain ⟨U,hu,hv⟩ := gauge (m+1) H h
  have near (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ m) :
      |(H i j * H j k * H k i).re - chart m i j k| < 1/100 :=
    hn i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega))
      k (Finset.mem_range.mpr (by omega)) hij hjk
  have edge (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) (hj : 1 ≤ j) (hj' : j ≤ m) (hne : i ≠ j) :
      |(U i j).re - chart m 0 (min i j) (max i j)| < 1/100 := by
    rw [(hu i j hi (by omega) hj (by omega) hne).2]
    exact near _ _ _ (by omega) (by omega) (by omega)
  apply oddcycle m hm ho U
  · intro i j hi hi' hj hj' hij
    exact (hu i j hi (by omega) hj (by omega) hij).1
  · intro i hi him
    have he := edge i (i+1) hi (by omega) (by omega) (by omega) (by omega)
    simpa [min_eq_left (Nat.le_succ i),max_eq_right (Nat.le_succ i),chart] using he
  · have he := edge m 1 (by omega) le_rfl le_rfl (by omega) (by omega)
    simpa [min_eq_right (show 1 ≤ m by omega),max_eq_left (show 1 ≤ m by omega),chart] using he
  · intro i hi hI
    have he := edge (i+2) i (by omega) hI hi (by omega) (by omega)
    rw [show chart m 0 (min (i+2) i) (max (i+2) i) = 0 by
          unfold chart; split_ifs <;> first | rfl | omega, sub_zero] at he
    exact he
  · have he := edge 2 m (by omega) (by omega) (by omega) le_rfl (by omega)
    rw [show chart m 0 (min 2 m) (max 2 m) = 0 by
          unfold chart; split_ifs <;> first | rfl | omega, sub_zero] at he
    exact he
  · have he := edge 1 (m-1) le_rfl (by omega) (by omega) (by omega) (by omega)
    rw [show chart m 0 (min 1 (m-1)) (max 1 (m-1)) = 0 by
          unfold chart; split_ifs <;> first | rfl | omega, sub_zero] at he
    exact he
  · intro i hi hI
    rw [hv i (i+1) (i+2) hi (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ht := near i (i+1) (i+2) (by omega) (by omega) hI
    rw [show chart m i (i+1) (i+2) = 0 by
          unfold chart; split_ifs <;> first | rfl | omega, sub_zero] at ht
    exact ht
  · rw [hv m 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ht := near 1 2 m (by omega) (by omega) le_rfl
    rw [show chart m 1 2 m = 0 by simp [chart], sub_zero] at ht
    rw [show H m 1 * H 1 2 * H 2 m = H 1 2 * H 2 m * H m 1 by ring]
    exact ht
  · rw [hv (m-1) m 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ht := near 1 (m-1) m (by omega) (by omega) le_rfl
    rw [show chart m 1 (m-1) m = 0 by
          simp [chart, Nat.sub_add_cancel (show 1 ≤ m by omega)], sub_zero] at ht
    rw [show H (m-1) m * H m 1 * H 1 (m-1) = H 1 (m-1) * H (m-1) m * H m 1 by ring]
    exact ht
end TLS01
