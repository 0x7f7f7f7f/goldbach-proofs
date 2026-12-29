import Mathlib

namespace EP

open Matrix

private def form {n : ℕ} (x y : Fin n → ℂ) : ℂ := dotProduct x (star y)

private theorem adj_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) (y : Fin m → ℂ) :
    form (A.mulVec x) y = form x (A.conjTranspose.mulVec y) := by
  unfold form
  rw [dotProduct_comm, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose,
    dotProduct_comm]

private theorem flow {n : ℕ} {s t : ℂ} {x y u v a b : Fin n → ℂ}
    (hx : s • x = u + a) (hy : t • y = v + b) :
    (s - star t) * form x y =
    (form u y - form x v) + (form a y - form x b) := by
  have e : (s - star t) * form x y = form (s • x) y - form x (t • y) := by
    simp only [form, smul_dotProduct, star_smul, dotProduct_smul, smul_eq_mul, sub_mul]
  rw [e, hx, hy]
  simp only [form, add_dotProduct, star_add, dotProduct_add]
  ring

theorem wave (m d : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ) :
    H.conjTranspose = H →
    let L := fun z : ℂ => z + z⁻¹
    let K := fun z : ℂ => L z • (1 : Matrix (Fin m) (Fin m) ℂ) - H - z • (C * C.conjTranspose)
    let B := fun u => C.conjTranspose.mulVec u
    let E := fun (z : ℂ) (a : Fin d → ℂ) =>
      (z⁻¹-z) • ((K z)⁻¹.mulVec (C.mulVec a))
    let ray := fun (z : ℂ) (a : Fin d → ℂ) (j : ℕ) =>
      (z⁻¹)^j • a + z^j • (B (E z a) - a)
    let pair := fun {n : ℕ} (u v : Fin n → ℂ) => ∑ i, u i * star (v i)
    (∀ (z w : ℂ), z ≠ 0 → w ≠ 0 → (K z).det ≠ 0 → (K w).det ≠ 0 →
      ∀ (a b : Fin d → ℂ) (N : ℕ),
      (L z - star (L w)) * (pair (E z a) (E w b) +
        ∑ j ∈ Finset.range N, pair (ray z a (j+1)) (ray w b (j+1))) =
      pair (ray z a (N+1)) (ray w b N) - pair (ray z a N) (ray w b (N+1)))
    := by
  intro hH L K B E ray pair z w hz hw hKz hKw a b N
  have start (s : ℂ) (x : Fin d → ℂ) : ray s x 0 = B (E s x) := by
    simp [ray]
  have core (s : ℂ) (hs : (K s).det ≠ 0) (x : Fin d → ℂ) :
      L s • E s x = H.mulVec (E s x) + C.mulVec (ray s x 1) := by
    have e : (K s).mulVec (E s x) = (s⁻¹-s) • C.mulVec x := by
      unfold E
      rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),
        one_mulVec]
    unfold K at e
    rw [sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
      sub_smul] at e
    simp only [ray, pow_one, B, mulVec_add, mulVec_smul, mulVec_sub, smul_sub]
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp e)]
    abel
  have step (s : ℂ) (hs : s ≠ 0) (x : Fin d → ℂ) (j : ℕ) :
      L s • ray s x (j+1) = ray s x j + ray s x (j+2) := by
    funext i
    simp only [L, ray, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ]
    field_simp
    ring
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, start, start]
    have h := flow (core z hKz a) (core w hKw b)
    have hc := adj_form C.conjTranspose (E z a) (ray w b 1)
    rw [conjTranspose_conjTranspose] at hc
    rw [adj_form H, hH, sub_self, zero_add, adj_form C, ← hc] at h
    exact h
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    have h := flow (step z hz a j) (step w hw b j)
    change _ + (L z - star (L w)) * form (ray z a (j+1)) (ray w b (j+1)) = _
    rw [h]
    unfold pair
    change form _ _ - form _ _ + _ = form _ _ - form _ _
    ring

end EP
