import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

private theorem unimod {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (h : A * B = 1) :
    IsUnit A.det := by
  have e : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact ⟨⟨A.det, B.det, e, (mul_comm _ _).trans e⟩, rfl⟩

private def u6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
     -2, -1, 0, 0, 0, 0;
     -3, -2, -1, 0, 0, 0;
     -4, -3, -2, -1, 0, 0;
     1, 2, 3, 2, 1, 2;
     4, 5, 6, 4, 2, 3]

private def v6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 2;
     0, 1, 0, 0, 0, 3;
     0, 0, 1, 0, -1, 4;
     0, 0, 0, 1, -2, 5;
     0, 0, 0, 0, 1, 0]

private def x6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
     2, -1, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0;
     0, -1, 2, -1, 0, 0;
     0, 0, -1, 2, -3, 2;
     0, -1, 0, 0, 2, -1]

private def y6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-2, 1, 0, 0, 0, 0;
     -3, 0, 1, 0, 0, 0;
     -4, 0, 0, 1, 0, 1;
     -5, 0, 0, 0, 1, 2;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0]

private def u7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0;
     -2, -1, 0, 0, 0, 0, 0;
     -3, -2, -1, 0, 0, 0, 0;
     -4, -3, -2, -1, 0, 0, 0;
     -5, -4, -3, -2, -1, 0, 0;
     2, 1, 0, 0, 0, 0, -1;
     0, -2, -4, -3, -2, -1, -3]

private def v7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 1, -2;
     1, 0, 0, 0, 0, 2, -4;
     0, 1, 0, 0, 0, 3, -6;
     0, 0, 1, 0, 0, 3, -5;
     0, 0, 0, 1, 0, 3, -4;
     0, 0, 0, 0, 1, 3, -3;
     0, 0, 0, 0, 0, 1, -3]

private def x7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0;
     2, -1, 0, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, -1, 2, 3, -1;
     0, -1, 0, 0, 0, -1, 0]

private def y7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0;
     -3, 0, 1, 0, 0, 0, 0;
     -4, 0, 0, 1, 0, 0, 1;
     -5, 0, 0, 0, 1, 0, 2;
     -6, 0, 0, 0, 0, 1, 3;
     3, 0, 0, 0, 0, 0, -2;
     1, 0, 0, 0, 0, 0, -1]

private def u8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0;
     -2, -1, 0, 0, 0, 0, 0, 0;
     -3, -2, -1, 0, 0, 0, 0, 0;
     -4, -3, -2, -1, 0, 0, 0, 0;
     -5, -4, -3, -2, -1, 0, 0, 0;
     -6, -5, -4, -3, -2, -1, 0, 0;
     -1, -3, -5, -4, -3, -2, -1, -3;
     5, 10, 15, 12, 9, 6, 3, 8]

private def v8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1, 1;
     1, 0, 0, 0, 0, 0, 2, 2;
     0, 1, 0, 0, 0, 0, 3, 3;
     0, 0, 1, 0, 0, 0, 4, 3;
     0, 0, 0, 1, 0, 0, 5, 3;
     0, 0, 0, 0, 1, 0, 6, 3;
     0, 0, 0, 0, 0, 1, 7, 3;
     0, 0, 0, 0, 0, 0, 0, 1]

private def x8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0;
     2, -1, 0, 0, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, 8, 3;
     0, -1, 0, 0, 0, 0, -3, -1]

private def y8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0, 0;
     -3, 0, 1, 0, 0, 0, 0, 0;
     -4, 0, 0, 1, 0, 0, 0, 1;
     -5, 0, 0, 0, 1, 0, 0, 2;
     -6, 0, 0, 0, 0, 1, 0, 3;
     -7, 0, 0, 0, 0, 0, 1, 4;
     1, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 1]

theorem smith : ∀ (n d m : ℕ), (n,d,m) ∈ [(6,3,36),(7,2,63),(8,1,120)] →
      let C : Matrix (Fin n) (Fin n) ℤ := fun i j =>
        if i = j then 2 else
        if (i.val+1 = j.val ∧ j.val < n-1) ∨ (j.val+1 = i.val ∧ i.val < n-1) ∨
          (i.val = 2 ∧ j.val = n-1) ∨ (j.val = 2 ∧ i.val = n-1) then -1 else 0
      (∃ U V : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
         U * C * V = Matrix.diagonal (fun i => if i.val+1 = n then (d:ℤ) else 1)) ∧
      (n:ℚ)/m = (if n = 6 then 1/6 else if n = 7 then 1/9 else 1/15) ∧
      (∀ p : ℕ, p.Prime →
        ((n:ℚ)-1 + (if p ∣ d then 1/(p:ℚ) else 1))/m =
        (if n = 6 ∧ p = 3 then 4/27 else if n = 7 ∧ p = 2 then 13/126 else (n:ℚ)/m)) := by
  intro n d m h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨⟨u6, v6, unimod _ x6 ?_, unimod _ y6 ?_, ?_⟩, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num
    · intro p hp
      simp only [Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
      by_cases h : p = 3
      · subst p
        norm_num
      · norm_num [h]
  · refine ⟨⟨u7, v7, unimod _ x7 ?_, unimod _ y7 ?_, ?_⟩, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num
    · intro p hp
      simp only [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
      by_cases h : p = 2
      · subst p
        norm_num
      · norm_num [h]
  · refine ⟨⟨u8, v8, unimod _ x8 ?_, unimod _ y8 ?_, ?_⟩, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · norm_num
    · intro p hp
      norm_num [hp.not_dvd_one]

end Weyl
