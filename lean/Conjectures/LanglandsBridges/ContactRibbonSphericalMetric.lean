import Mathlib
import Conjectures.LanglandsBridges.RamifiedNormIntegrality

namespace RibC
def W : Fin 3 → Fin 8 → Fin 4 → ℤ := fun (v : Fin 3) =>
        if v = 0 then
          (![![2,0,0,0], ![-2,0,0,0], ![0,2,0,0], ![0,-2,0,0],
             ![0,0,2,0], ![0,0,-2,0], ![0,0,0,2], ![0,0,0,-2]] : Fin 8 → Fin 4 → ℤ)
        else
          let a : ℤ := if v = 1 then 1 else -1
          ![![1,1,1,a], ![1,1,-1,-a], ![1,-1,1,-a], ![1,-1,-1,a],
            ![-1,1,1,-a], ![-1,1,-1,a], ![-1,-1,1,a], ![-1,-1,-1,-a]]

variable {K : Type} [Field K]

noncomputable def X := fun (v : Fin 3) (r : Fin 4 → ℤ) (c : K) =>
        Matrix.of fun (j l : Fin 8) =>
          if j = l then (1 : K) else if W v j = W v l + r then c else 0

noncomputable def M (a I t : K) := fun (u x v y : K) (w : Fin 3) =>
          X w ![2,0,2,0] u * X w ![2,0,0,2] x *
          X w ![2,0,0,-2] x * X w ![2,0,-2,0] (I * u) *
          X w ![0,-2,2,0] v * X w ![0,-2,0,2] y *
          X w ![0,-2,0,-2] y * X w ![0,-2,-2,0] (I * v) *
          X w ![2,-2,0,0] t *
          Matrix.diagonal (fun j : Fin 8 =>
            let n := W w j 0 + W w j 1
            if n = 2 then a else if n = -2 then a⁻¹ else 1)

theorem step (A : Matrix (Fin 8) (Fin 8) K) (w : Fin 3) (r : Fin 4 → ℤ)
    (p q f g : Fin 8)
    (h : ∀ j l, W w j = W w l + r ↔ (j = p ∧ l = q) ∨ (j = f ∧ l = g))
    (h1 : p ≠ q) (h2 : f ≠ g) (h3 : p ≠ f)
    (c : K) (j l : Fin 8) :
    (A * X w r c) j l = A j l + (if l = q then A j p * c else 0) +
                           (if l = g then A j f * c else 0) := by
  have hh (k : Fin 8) :
      A j k * X w r c k l = (if k = l then A j l else 0) +
        (if k = p then (if l = q then A j p * c else 0) else 0) +
        (if k = f then (if l = g then A j f * c else 0) else 0) := by
    simp only [X, Matrix.of_apply, h]
    by_cases hk : k = p
    · subst k
      by_cases hl : l = q
      · subst l
        simp [h1, h3]
      · by_cases hpl : p = l
        · subst l; simp [h1, h3]
        · simp [hpl, h3, hl]
    · by_cases hf : k = f
      · subst k
        by_cases hl : l = g
        · subst l
          simp [hk, h2]
        · by_cases hfl : f = l
          · subst l; simp [hk, h2]
          · simp [hk, hfl, hl]
      · by_cases hkl : k = l
        · subst l; simp [hk, hf]
        · simp [hk, hf, hkl]
  simp only [Matrix.mul_apply, hh, Finset.sum_add_distrib]
  simp

set_option maxHeartbeats 400000 in
theorem step00 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![2,0,2,0] c) j l = A j l + (if l = 1 then A j 4 * c else 0) +
                           (if l = 5 then A j 0 * c else 0) :=
  step A _ _ 4 1 0 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step01 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![2,0,0,2] c) j l = A j l + (if l = 1 then A j 6 * c else 0) +
                           (if l = 7 then A j 0 * c else 0) :=
  step A _ _ 6 1 0 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step02 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![2,0,0,-2] c) j l = A j l + (if l = 1 then A j 7 * c else 0) +
                           (if l = 6 then A j 0 * c else 0) :=
  step A _ _ 7 1 0 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step03 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![2,0,-2,0] c) j l = A j l + (if l = 1 then A j 5 * c else 0) +
                           (if l = 4 then A j 0 * c else 0) :=
  step A _ _ 5 1 0 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step04 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![0,-2,2,0] c) j l = A j l + (if l = 2 then A j 4 * c else 0) +
                           (if l = 5 then A j 3 * c else 0) :=
  step A _ _ 4 2 3 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step05 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![0,-2,0,2] c) j l = A j l + (if l = 2 then A j 6 * c else 0) +
                           (if l = 7 then A j 3 * c else 0) :=
  step A _ _ 6 2 3 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step06 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![0,-2,0,-2] c) j l = A j l + (if l = 2 then A j 7 * c else 0) +
                           (if l = 6 then A j 3 * c else 0) :=
  step A _ _ 7 2 3 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step07 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![0,-2,-2,0] c) j l = A j l + (if l = 2 then A j 5 * c else 0) +
                           (if l = 4 then A j 3 * c else 0) :=
  step A _ _ 5 2 3 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step08 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 0 ![2,-2,0,0] c) j l = A j l + (if l = 1 then A j 3 * c else 0) +
                           (if l = 2 then A j 0 * c else 0) :=
  step A _ _ 3 1 0 2 (by decide +kernel) (by decide) (by decide) (by decide) c j l

theorem start0 (c : K) (j l : Fin 8) :
    (X 0 ![2,0,2,0] c) j l = (1 : Matrix (Fin 8) (Fin 8) K) j l + (if l = 1 then (1 : Matrix (Fin 8) (Fin 8) K) j 4 * c else 0) +
                           (if l = 5 then (1 : Matrix (Fin 8) (Fin 8) K) j 0 * c else 0) := by
  rw [← one_mul (X 0 ![2,0,2,0] c)]
  exact step00 1 c j l

set_option maxHeartbeats 400000 in
theorem col00 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 0 = ![a,0,0,0,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col01 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 1 = ![(x^2+I*u^2)/a,a⁻¹,0,t/a,u/a,I*(u/a),x/a,x/a] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col02 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 2 = ![t*a,0,a,(y^2+I*v^2)*a,v*a,I*(v*a),y*a,y*a] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col03 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 3 = ![0,0,0,a⁻¹,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col04 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 4 = ![I*u,0,0,I*v,1,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col05 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 5 = ![u,0,0,v,0,1,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col06 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 6 = ![x,0,0,y,0,0,1,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col07 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 0 j 7 = ![x,0,0,y,0,0,0,1] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start0, step01, step02, step03, step04, step05, step06, step07, step08, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem step10 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![2,0,2,0] c) j l = A j l + (if l = 5 then A j 0 * c else 0) +
                           (if l = 7 then A j 2 * c else 0) :=
  step A _ _ 0 5 2 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step11 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![2,0,0,2] c) j l = A j l + (if l = 4 then A j 0 * c else 0) +
                           (if l = 7 then A j 3 * c else 0) :=
  step A _ _ 0 4 3 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step12 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![2,0,0,-2] c) j l = A j l + (if l = 5 then A j 1 * c else 0) +
                           (if l = 6 then A j 2 * c else 0) :=
  step A _ _ 1 5 2 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step13 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![2,0,-2,0] c) j l = A j l + (if l = 4 then A j 1 * c else 0) +
                           (if l = 6 then A j 3 * c else 0) :=
  step A _ _ 1 4 3 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step14 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![0,-2,2,0] c) j l = A j l + (if l = 1 then A j 2 * c else 0) +
                           (if l = 5 then A j 6 * c else 0) :=
  step A _ _ 2 1 6 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step15 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![0,-2,0,2] c) j l = A j l + (if l = 1 then A j 3 * c else 0) +
                           (if l = 4 then A j 6 * c else 0) :=
  step A _ _ 3 1 6 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step16 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![0,-2,0,-2] c) j l = A j l + (if l = 0 then A j 2 * c else 0) +
                           (if l = 5 then A j 7 * c else 0) :=
  step A _ _ 2 0 7 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step17 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![0,-2,-2,0] c) j l = A j l + (if l = 0 then A j 3 * c else 0) +
                           (if l = 4 then A j 7 * c else 0) :=
  step A _ _ 3 0 7 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step18 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 1 ![2,-2,0,0] c) j l = A j l + (if l = 4 then A j 2 * c else 0) +
                           (if l = 5 then A j 3 * c else 0) :=
  step A _ _ 2 4 3 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

theorem start1 (c : K) (j l : Fin 8) :
    (X 1 ![2,0,2,0] c) j l = (1 : Matrix (Fin 8) (Fin 8) K) j l + (if l = 5 then (1 : Matrix (Fin 8) (Fin 8) K) j 0 * c else 0) +
                           (if l = 7 then (1 : Matrix (Fin 8) (Fin 8) K) j 2 * c else 0) := by
  rw [← one_mul (X 1 ![2,0,2,0] c)]
  exact step10 1 c j l

set_option maxHeartbeats 400000 in
theorem col10 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 0 = ![a,0,y*a,I*(v*a),0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col11 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 1 = ![0,a,v*a,y*a,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col12 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 2 = ![0,0,1,0,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col13 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 3 = ![0,0,0,1,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col14 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 4 = ![x,I*u,x*y+I*u*v+t,I*(x*v+u*y),1,0,y,I*v] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col15 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 5 = ![u,x,x*v+u*y,x*y+I*u*v+t,0,1,v,y] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col16 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 6 = ![0,0,x/a,I*(u/a),0,0,a⁻¹,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col17 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 1 j 7 = ![0,0,u/a,x/a,0,0,0,a⁻¹] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start1, step11, step12, step13, step14, step15, step16, step17, step18, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem step20 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![2,0,2,0] c) j l = A j l + (if l = 5 then A j 0 * c else 0) +
                           (if l = 7 then A j 2 * c else 0) :=
  step A _ _ 0 5 2 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step21 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![2,0,0,2] c) j l = A j l + (if l = 5 then A j 1 * c else 0) +
                           (if l = 6 then A j 2 * c else 0) :=
  step A _ _ 1 5 2 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step22 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![2,0,0,-2] c) j l = A j l + (if l = 4 then A j 0 * c else 0) +
                           (if l = 7 then A j 3 * c else 0) :=
  step A _ _ 0 4 3 7 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step23 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![2,0,-2,0] c) j l = A j l + (if l = 4 then A j 1 * c else 0) +
                           (if l = 6 then A j 3 * c else 0) :=
  step A _ _ 1 4 3 6 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step24 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![0,-2,2,0] c) j l = A j l + (if l = 1 then A j 2 * c else 0) +
                           (if l = 5 then A j 6 * c else 0) :=
  step A _ _ 2 1 6 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step25 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![0,-2,0,2] c) j l = A j l + (if l = 0 then A j 2 * c else 0) +
                           (if l = 5 then A j 7 * c else 0) :=
  step A _ _ 2 0 7 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step26 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![0,-2,0,-2] c) j l = A j l + (if l = 1 then A j 3 * c else 0) +
                           (if l = 4 then A j 6 * c else 0) :=
  step A _ _ 3 1 6 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step27 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![0,-2,-2,0] c) j l = A j l + (if l = 0 then A j 3 * c else 0) +
                           (if l = 4 then A j 7 * c else 0) :=
  step A _ _ 3 0 7 4 (by decide +kernel) (by decide) (by decide) (by decide) c j l

set_option maxHeartbeats 400000 in
theorem step28 (A : Matrix (Fin 8) (Fin 8) K) (c : K) (j l : Fin 8) :
    (A * X 2 ![2,-2,0,0] c) j l = A j l + (if l = 4 then A j 2 * c else 0) +
                           (if l = 5 then A j 3 * c else 0) :=
  step A _ _ 2 4 3 5 (by decide +kernel) (by decide) (by decide) (by decide) c j l

theorem start2 (c : K) (j l : Fin 8) :
    (X 2 ![2,0,2,0] c) j l = (1 : Matrix (Fin 8) (Fin 8) K) j l + (if l = 5 then (1 : Matrix (Fin 8) (Fin 8) K) j 0 * c else 0) +
                           (if l = 7 then (1 : Matrix (Fin 8) (Fin 8) K) j 2 * c else 0) := by
  rw [← one_mul (X 2 ![2,0,2,0] c)]
  exact step20 1 c j l

set_option maxHeartbeats 400000 in
theorem col20 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 0 = ![a,0,y*a,I*(v*a),0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col21 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 1 = ![0,a,v*a,y*a,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col22 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 2 = ![0,0,1,0,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col23 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 3 = ![0,0,0,1,0,0,0,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col24 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 4 = ![x,I*u,x*y+I*u*v+t,I*(x*v+u*y),1,0,y,I*v] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col25 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 5 = ![u,x,x*v+u*y,x*y+I*u*v+t,0,1,v,y] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col26 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 6 = ![0,0,x/a,I*(u/a),0,0,a⁻¹,0] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem col27 [CharP K 2] (a I t u x v y : K) (j : Fin 8) :
    M a I t u x v y 2 j 7 = ![0,0,u/a,x/a,0,0,0,a⁻¹] j := by
  unfold M
  rw [Matrix.mul_diagonal]
  simp [start2, step21, step22, step23, step24, step25, step26, step27, step28, W, Matrix.one_apply]
  fin_cases j <;> norm_num <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 400000 in
theorem allEntries [CharP K 2] (a I t u x v y : K) (P : K → Prop)
    (h0 : P (a)) (h1 : P (0)) (h2 : P ((x^2+I*u^2)/a)) (h3 : P (a⁻¹)) (h4 : P (t/a)) (h5 : P (u/a)) (h6 : P (I*(u/a))) (h7 : P (x/a)) (h8 : P (t*a)) (h9 : P ((y^2+I*v^2)*a)) (h10 : P (v*a)) (h11 : P (I*(v*a))) (h12 : P (y*a)) (h13 : P (I*u)) (h14 : P (I*v)) (h15 : P (1)) (h16 : P (u)) (h17 : P (v)) (h18 : P (x)) (h19 : P (y)) (h20 : P (x*y+I*u*v+t)) (h21 : P (I*(x*v+u*y))) (h22 : P (x*v+u*y)) :
    ∀ (w : Fin 3) (j l : Fin 8), P (M a I t u x v y w j l) := by
  intro w j l
  fin_cases w <;> fin_cases l
  · refine (congrArg P (col00 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h0
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col01 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h2
    · exact h3
    · exact h1
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h7
  · refine (congrArg P (col02 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h8
    · exact h1
    · exact h0
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h12
  · refine (congrArg P (col03 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h1
    · exact h3
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col04 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h13
    · exact h1
    · exact h1
    · exact h14
    · exact h15
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col05 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h16
    · exact h1
    · exact h1
    · exact h17
    · exact h1
    · exact h15
    · exact h1
    · exact h1
  · refine (congrArg P (col06 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h18
    · exact h1
    · exact h1
    · exact h19
    · exact h1
    · exact h1
    · exact h15
    · exact h1
  · refine (congrArg P (col07 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h18
    · exact h1
    · exact h1
    · exact h19
    · exact h1
    · exact h1
    · exact h1
    · exact h15
  · refine (congrArg P (col10 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h0
    · exact h1
    · exact h12
    · exact h11
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col11 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h0
    · exact h10
    · exact h12
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col12 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h15
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col13 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h1
    · exact h15
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col14 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h18
    · exact h13
    · exact h20
    · exact h21
    · exact h15
    · exact h1
    · exact h19
    · exact h14
  · refine (congrArg P (col15 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h16
    · exact h18
    · exact h22
    · exact h20
    · exact h1
    · exact h15
    · exact h17
    · exact h19
  · refine (congrArg P (col16 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h7
    · exact h6
    · exact h1
    · exact h1
    · exact h3
    · exact h1
  · refine (congrArg P (col17 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h5
    · exact h7
    · exact h1
    · exact h1
    · exact h1
    · exact h3
  · refine (congrArg P (col20 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h0
    · exact h1
    · exact h12
    · exact h11
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col21 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h0
    · exact h10
    · exact h12
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col22 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h15
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col23 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h1
    · exact h15
    · exact h1
    · exact h1
    · exact h1
    · exact h1
  · refine (congrArg P (col24 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h18
    · exact h13
    · exact h20
    · exact h21
    · exact h15
    · exact h1
    · exact h19
    · exact h14
  · refine (congrArg P (col25 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h16
    · exact h18
    · exact h22
    · exact h20
    · exact h1
    · exact h15
    · exact h17
    · exact h19
  · refine (congrArg P (col26 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h7
    · exact h6
    · exact h1
    · exact h1
    · exact h3
    · exact h1
  · refine (congrArg P (col27 a I t u x v y j)).mpr ?_
    fin_cases j
    · exact h1
    · exact h1
    · exact h5
    · exact h7
    · exact h1
    · exact h1
    · exact h1
    · exact h3

set_option maxHeartbeats 400000 in
theorem amb [CharP K 2] (R : Subring K) (d a I t B C : K) (ha : a ≠ 0) (hd : d ∈ R)
    (haR : a ∈ R) (hiR : I ∈ R)
    (sur : Function.Surjective (fun p : K × K => p.1^2 + I * p.2^2))
    (N : ∀ p : K × K, p.1^2 + I * p.2^2 ∈ R ↔ p.1 ∈ R ∧ p.2 ∈ R) :
    let pole := fun z : K => d*z ∈ R
    (∃ u x v y : K, B = x^2 + I*u^2 ∧ C = y^2 + I*v^2 ∧
      ∀ (w : Fin 3) (j l : Fin 8), pole (M a I t u x v y w j l)) ↔
    pole a ∧ pole (a⁻¹) ∧ pole (t * a) ∧ pole (t / a) ∧ pole (B / a) ∧ pole (C * a) := by
  intro pole
  constructor
  · rintro ⟨u,x,v,y,rfl,rfl,h⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have H := h 0 0 0; rw [col00] at H; exact H
    · have H := h 0 1 1; rw [col01] at H; exact H
    · have H := h 0 0 2; rw [col02] at H; exact H
    · have H := h 0 3 1; rw [col01] at H; exact H
    · have H := h 0 0 1; rw [col01] at H; exact H
    · have H := h 0 3 2; rw [col02] at H; exact H
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    obtain ⟨⟨x,u⟩,hx⟩ := sur B
    obtain ⟨⟨y,v⟩,hy⟩ := sur C
    change x^2+I*u^2 = B at hx
    change y^2+I*v^2 = C at hy
    subst B C
    refine ⟨u,x,v,y,rfl,rfl,?_⟩
    have xp : pole (x/a) ∧ pole (u/a) := by
      apply (N (d*(x/a),d*(u/a))).mp
      convert R.mul_mem h2 h5 using 1
      dsimp
      ring
    have yp : pole y ∧ pole v := by
      apply (N (d*y,d*v)).mp
      convert R.mul_mem h2 h6 using 1
      dsimp
      field_simp
    have xy : pole (x*y+I*u*v) ∧ pole (x*v+u*y) := by
      apply (N (d*(x*y+I*u*v),d*(x*v+u*y))).mp
      convert R.mul_mem h5 h6 using 1
      dsimp
      field_simp
      ring_nf
      have four : (4 : K) = 0 := by
        rw [show (4 : K) = 2+2 by norm_num, CharTwo.add_self_eq_zero]
      simp [four]
    have r {z c : K} (hz : pole z) (hc : c ∈ R) : pole (z*c) := by
      change d*(z*c) ∈ R
      rw [← mul_assoc]
      exact R.mul_mem hz hc
    have l {z : K} (hz : pole z) : pole (I*z) := by
      rw [mul_comm]
      exact r hz hiR
    have Xx : pole x := by simpa [ha] using r xp.1 haR
    have Xu : pole u := by simpa [ha] using r xp.2 haR
    have Tt : pole t := by simpa [ha] using r h4 haR
    have Xy : pole (x*y+I*u*v+t) := by
      unfold pole
      rw [mul_add]
      exact R.add_mem xy.1 Tt
    have Zo : pole 0 := by simp [pole]
    have On : pole 1 := by simpa [pole] using hd
    exact allEntries a I t u x v y pole h1 Zo h5 h2 h4 xp.2 (l xp.2) xp.1 h3 h6 (r yp.2 haR) (l (r yp.2 haR)) (r yp.1 haR) (l Xu) (l yp.2) On Xu yp.2 Xx yp.1 Xy (l xy.2) xy.2

set_option maxHeartbeats 400000 in
theorem sand (R : Subring K) (d a t B C : K) (ha : a ≠ 0) :
  let pole := fun z : K => d * z ∈ R
  let move := fun z : (K × K) × (K × K) =>
    ((a * z.1.1, z.1.2 / a),
     (a * z.2.1 + t * (a * z.1.1) + B * (z.1.2 / a),
      z.2.2 / a + C * (a * z.1.1) - t * (z.1.2 / a)))
  let O := {z : (K × K) × (K × K) |
    z.1.1 ∈ R ∧ z.1.2 ∈ R ∧
    z.2.1 ∈ R ∧ z.2.2 ∈ R}
  let L := Set.image move O
  let sandwich := (∀ z ∈ O, d • z ∈ L) ∧ (∀ z ∈ L, d • z ∈ O)
  let entries := pole a ∧ pole (a⁻¹) ∧ pole (t * a) ∧ pole (t / a) ∧
    pole (B / a) ∧ pole (C * a)
  sandwich ↔ entries := by
  intro pole move O L sandwich entries
  constructor
  · intro h
    have f := h.2 _ (show move ((1,0),(0,0)) ∈ L from ⟨_, 
      show ((1,0),(0,0)) ∈ O from ⟨R.one_mem,R.zero_mem,R.zero_mem,R.zero_mem⟩, rfl⟩)
    have g := h.2 _ (show move ((0,1),(0,0)) ∈ L from ⟨_, 
      show ((0,1),(0,0)) ∈ O from ⟨R.zero_mem,R.one_mem,R.zero_mem,R.zero_mem⟩, rfl⟩)
    simp [O, move, div_eq_mul_inv] at f g
    unfold entries pole
    simp only [div_eq_mul_inv]
    exact ⟨f.1, g.1, f.2.1, g.2.2, g.2.1, f.2.2⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    unfold pole at h1 h2 h3 h4 h5 h6
    constructor
    · rintro ⟨⟨i,j⟩,k,l⟩ ⟨hi,hj,hk,hl⟩
      refine ⟨((d*a⁻¹*i,d*a*j),(d*a⁻¹*k-d*(t/a)*i-d*(B/a)*j,
          d*a*l-d*(C*a)*i+d*(t*a)*j)), ?_, ?_⟩
      · exact ⟨R.mul_mem h2 hi, R.mul_mem h1 hj,
          R.sub_mem (R.sub_mem (R.mul_mem h2 hk) (R.mul_mem h4 hi)) (R.mul_mem h5 hj),
          R.add_mem (R.sub_mem (R.mul_mem h1 hl) (R.mul_mem h6 hi)) (R.mul_mem h3 hj)⟩
      · simp only [move, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
        refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring
    · rintro _ ⟨⟨⟨i,j⟩,k,l⟩,⟨hi,hj,hk,hl⟩,rfl⟩
      change d*(a*i) ∈ R ∧ d*(j/a) ∈ R ∧ d*(a*k+t*(a*i)+B*(j/a)) ∈ R ∧
             d*(l/a+C*(a*i)-t*(j/a)) ∈ R
      rw [show d*(a*i) = d*a*i by ring, show d*(j/a) = d*a⁻¹*j by ring,
        show d*(a*k+t*(a*i)+B*(j/a)) = d*a*k+d*(t*a)*i+d*(B/a)*j by ring,
        show d*(l/a+C*(a*i)-t*(j/a)) = d*a⁻¹*l+d*(C*a)*i-d*(t/a)*j by ring]
      exact ⟨R.mul_mem h1 hi, R.mul_mem h2 hj,
        R.add_mem (R.add_mem (R.mul_mem h1 hk) (R.mul_mem h3 hi)) (R.mul_mem h5 hj),
        R.sub_mem (R.add_mem (R.mul_mem h2 hl) (R.mul_mem h6 hi)) (R.mul_mem h4 hj)⟩

end RibC

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.ContactRibbonSphericalMetric : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (i : PowerSeries k), PowerSeries.order i = 1 →
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let I := inc i
      let W := fun (v : Fin 3) =>
        if v = 0 then
          (![![2,0,0,0], ![-2,0,0,0], ![0,2,0,0], ![0,-2,0,0],
             ![0,0,2,0], ![0,0,-2,0], ![0,0,0,2], ![0,0,0,-2]] : Fin 8 → Fin 4 → ℤ)
        else
          let a : ℤ := if v = 1 then 1 else -1
          ![![1,1,1,a], ![1,1,-1,-a], ![1,-1,1,-a], ![1,-1,-1,a],
            ![-1,1,1,-a], ![-1,1,-1,a], ![-1,-1,1,a], ![-1,-1,-1,-a]]
      let X := fun (v : Fin 3) (r : Fin 4 → ℤ) (c : K) =>
        Matrix.of fun (j l : Fin 8) =>
          if j = l then (1 : K) else if W v j = W v l + r then c else 0
      ∀ (m q : ℕ) (B C t : K),
        let a := s ^ q
        let M := fun (u x v y : K) (w : Fin 3) =>
          X w ![2,0,2,0] u * X w ![2,0,0,2] x *
          X w ![2,0,0,-2] x * X w ![2,0,-2,0] (I * u) *
          X w ![0,-2,2,0] v * X w ![0,-2,0,2] y *
          X w ![0,-2,0,-2] y * X w ![0,-2,-2,0] (I * v) *
          X w ![2,-2,0,0] t *
          Matrix.diagonal (fun j : Fin 8 =>
            let n := W w j 0 + W w j 1
            if n = 2 then a else if n = -2 then a⁻¹ else 1)
        let pole := fun b : K => s ^ m * b ∈ Set.range inc
        let ambient := ∃ u x v y : K,
          B = x ^ 2 + I * u ^ 2 ∧ C = y ^ 2 + I * v ^ 2 ∧
          ∀ (w : Fin 3) (j l : Fin 8), pole (M u x v y w j l)
        let move := fun z : (K × K) × (K × K) =>
          ((a * z.1.1, z.1.2 / a),
           (a * z.2.1 + t * (a * z.1.1) + B * (z.1.2 / a),
            z.2.2 / a + C * (a * z.1.1) - t * (z.1.2 / a)))
        let O := {z : (K × K) × (K × K) |
          z.1.1 ∈ Set.range inc ∧ z.1.2 ∈ Set.range inc ∧
          z.2.1 ∈ Set.range inc ∧ z.2.2 ∈ Set.range inc}
        let L := Set.image move O
        let sandwich := (∀ z ∈ O, s ^ m • z ∈ L) ∧ (∀ z ∈ L, s ^ m • z ∈ O)
        let entries := pole a ∧ pole (a⁻¹) ∧ pole (t * a) ∧ pole (t / a) ∧
          pole (B / a) ∧ pole (C * a)
        (ambient ↔ sandwich) ∧ (sandwich ↔ entries)) := by
  intro k hk halg hchar i hi K inc s I W X m q B C t a M pole ambient move O L sandwich entries
  have hne : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hc : PowerSeries.coeff 1 i ≠ 0 := by
    simpa [hi] using PowerSeries.coeff_order hne
  obtain ⟨hN, -, hR, -⟩ := Conjectures.LanglandsBridges.RamifiedNormIntegrality k
    (fun x => IsAlgClosed.exists_pow_nat_eq x (by decide)) i hc
  let R : Subring K := inc.range
  have hs : s ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero (R := k)
      ((IsFractionRing.injective (PowerSeries k) K) (h.trans (map_zero inc).symm))
  have ha : a ≠ 0 := pow_ne_zero q hs
  have hsR : s ∈ R := ⟨PowerSeries.X, rfl⟩
  have he : sandwich ↔ entries := RibC.sand R (s^m) a t B C ha
  haveI : CharP K 2 := charP_of_injective_ringHom (inc.comp (PowerSeries.C (R := k))).injective 2
  have hb : ambient ↔ entries := RibC.amb R (s^m) a I t B C ha (R.pow_mem hsR m)
    (R.pow_mem hsR q) ⟨i,rfl⟩ hN.surjective hR
  exact ⟨hb.trans he.symm, he⟩
