import Mathlib
namespace TLS01

theorem gauge (N : ℕ) (H : ℕ → ℕ → ℂ)
    (h : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      H j i = star (H i j) ∧ ‖H i j‖ = 1) :
    ∃ U : ℕ → ℕ → ℂ, (∀ i j, 0 < i → i < N → 0 < j → j < N → i ≠ j →
      ‖U i j‖ = 1 ∧ (U i j).re = (H 0 (min i j) * H (min i j) (max i j) * H (max i j) 0).re) ∧
      (∀ i j k, 0 < i → i < N → 0 < j → j < N → 0 < k → k < N →
        (U i j * U j k * U k i).re = (H i j * H j k * H k i).re) := by
  have edge (i j : ℕ) (hi : i < N) (hj : j < N) (hne : i ≠ j) :=
    h i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hne
  have cancel (i : ℕ) (hi : 0 < i) (hN : i < N) : H 0 i * H i 0 = 1 := by
    obtain ⟨he,hn⟩ := edge 0 i (hi.trans hN) hN hi.ne
    rw [he, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  refine ⟨fun i j => H 0 i * H i j * H j 0,?_,?_⟩
  · intro i j hi hI hj hJ hij
    have hn := hi.trans hI
    constructor
    · rw [norm_mul,norm_mul,(edge 0 i hn hI hi.ne).2,(edge i j hI hJ hij).2,
          (edge j 0 hJ hn hj.ne').2,one_mul,one_mul]
    rcases le_total i j with hle|hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, (edge j 0 hJ hn hj.ne').1,
          (edge i j hI hJ hij).1, (edge 0 i hn hI hi.ne).1, ← star_mul, ← star_mul,
          Complex.star_def, Complex.conj_re, ← mul_assoc]
  · intro i j k hi hI hj hJ hk hK
    apply congrArg Complex.re
    calc
      _ = (H 0 i * H i 0) * (H 0 j * H j 0) * (H 0 k * H k 0) *
          (H i j * H j k * H k i) := by ring
      _ = _ := by rw [cancel i hi hI,cancel j hj hJ,cancel k hk hK,one_mul,one_mul,one_mul]
end TLS01
