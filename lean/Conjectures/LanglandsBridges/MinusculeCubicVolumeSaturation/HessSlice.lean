import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate

noncomputable section
open scoped Classical
namespace MCV
namespace HessSlice

private abbrev Leg := Fin 3 × Fin 8
private abbrev Idx := Fin 3 ⊕ Leg
private def slot : Fin 3 → I := ![0,14,26]

-- Each group has eight vertices, paired from its two ends toward the middle.
private def vertex (i : Leg) : I :=
  ![![16,18,20,21,22,23,24,25],
    ![7,9,10,12,13,15,17,19],
    ![1,2,3,4,5,6,8,11]] i.1 i.2

private def mate (i : Leg) : Leg := (i.1, 7 - i.2)

private def order : Idx ≃ I :=
  Equiv.ofBijective (Sum.elim slot vertex) (by decide +kernel)

private def flipLeg : Equiv.Perm Idx :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective mate (by decide +kernel))

private theorem centre_tri : ∀ i j k : Fin 3,
    tri (slot i) (slot j) (slot k) ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cross_tri : ∀ (i : Leg) (j k : Fin 3),
    ¬tri (vertex i) (slot j) (slot k) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem leg_tri : ∀ (i j : Leg) (k : Fin 3),
    tri (vertex i) (vertex (mate j)) (slot k) ↔ i = j ∧ i.1 = k := by
  decide +kernel

variable {c : Cub ℚ} {x : V ℚ}

private theorem centre_entry (hs : Sym c) (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k)
    (i j k : Fin 3) :
    c ![slot i, slot j, slot k] =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then c ![0,14,26] else 0 := by
  split
  · rename_i h
    have hb : ∀ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k →
        Function.Bijective ![i,j,k] := by decide +kernel
    let p := Equiv.ofBijective ![i,j,k] (hb i j k h)
    have he : ![slot i, slot j, slot k] = slot ∘ p := by
      funext r
      fin_cases r <;> rfl
    rw [he]
    exact hs slot p
  · rename_i h
    exact not_ne_iff.mp (fun hn => h ((centre_tri i j k).mp ((ht _ _ _).mp hn)))

private def supported (x : V ℚ) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 14 → i ≠ 26 → x i = 0

private theorem sum_support (hx : supported x) (f : I → ℚ) (hf : ∀ i, x i = 0 → f i = 0) :
    ∑ i, f i = ∑ k, f (slot k) := by
  trans ∑ i ∈ ({0,14,26} : Finset I), f i
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i (hx i hi.1 hi.2.1 hi.2.2)
  · simp [slot, Fin.sum_univ_succ]

private theorem hess_support (hx : supported x) (i j : I) :
    hess c x i j = ∑ k, c ![i,j,slot k] * x (slot k) := by
  exact sum_support hx (fun k => c ![i,j,k] * x k) (by intro k hk; rw [hk, mul_zero])

private def triangle (d : ℚ) (x : V ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, d * x 26, d * x 14; d * x 26, 0, d * x 0; d * x 14, d * x 0, 0]

private theorem centre_hess (hs : Sym c) (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k)
    (hx : supported x) :
    (hess c x).submatrix slot slot = triangle (c ![0,14,26]) x := by
  ext i j
  rw [Matrix.submatrix_apply, hess_support hx]
  simp_rw [centre_entry hs ht]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, slot, triangle]

private theorem form_slice (hs : Sym c) (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k)
    (hx : supported x) :
    form c x x x = 6 * c ![0,14,26] * (x 0 * x 14 * x 26) := by
  calc
    form c x x x = ∑ i, ∑ j, x i * x j * hess c x i j := by
      simp only [form, hess, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ i, ∑ j, x (slot i) * x j * hess c x (slot i) j := by
      exact sum_support hx (fun i => ∑ j, x i * x j * hess c x i j)
        (by intro i hi; simp [hi])
    _ = ∑ i, ∑ j, x (slot i) * x (slot j) * (hess c x).submatrix slot slot i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_support hx (fun j => x (slot i) * x j * hess c x (slot i) j)
        (by intro j hj; simp [hj])
    _ = _ := by
      rw [centre_hess hs ht hx]
      simp [Fin.sum_univ_succ, slot, triangle]
      ring

private theorem cross_zero (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k) (hx : supported x)
    (i : Leg) (j : Fin 3) : hess c x (vertex i) (slot j) = 0 := by
  rw [hess_support hx]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz : c ![vertex i, slot j, slot k] = 0 :=
    not_ne_iff.mp fun hn => cross_tri i j k ((ht _ _ _).mp hn)
  rw [hz, zero_mul]

private def coeff (c : Cub ℚ) (i : Leg) : ℚ := c ![vertex i,vertex (mate i),slot i.1]

private theorem leg_hess (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k)
    (hx : supported x) (i j : Leg) :
    hess c x (vertex i) (vertex (mate j)) =
      Matrix.diagonal (fun r : Leg => coeff c r * x (slot r.1)) i j := by
  rw [hess_support hx, Matrix.diagonal_apply]
  have hz (k : Fin 3) (h : ¬(i = j ∧ i.1 = k)) :
      c ![vertex i, vertex (mate j), slot k] * x (slot k) = 0 := by
    have hc : c ![vertex i, vertex (mate j), slot k] = 0 :=
      not_ne_iff.mp fun hn => h ((leg_tri i j k).mp ((ht _ _ _).mp hn))
    rw [hc, zero_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    subst j
    exact Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)
      (fun k _ h => hz k (fun h' => h h'.2.symm))
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun k _ => hz k fun h => hij h.1

private def sgn : ℚ := ((Equiv.Perm.sign flipLeg : ℤ) : ℚ)

private theorem triangle_det (d : ℚ) (x : V ℚ) :
    (triangle d x).det = 2 * d ^ 3 * (x 0 * x 14 * x 26) := by
  simp [Matrix.det_fin_three, triangle]
  ring

private theorem leg_prod (x : V ℚ) :
    (∏ i : Leg, x (slot i.1)) = (x 0 * x 14 * x 26) ^ 8 := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_succ, slot, mul_pow, mul_assoc]

-- The central triangle contributes one factor of each coordinate and the legs
-- contribute eight more. Only the permutation of the columns changes the sign.
private theorem det_slice (hs : Sym c) (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k)
    (hx : supported x) :
    sgn * (hess c x).det =
      (2 * c ![0,14,26] ^ 3 * ∏ i, coeff c i) * (x 0 * x 14 * x 26) ^ 9 := by
  let M := ((hess c x).submatrix order order).submatrix id flipLeg
  have he : M = Matrix.fromBlocks (triangle (c ![0,14,26]) x) M.toBlocks₁₂ 0
      (Matrix.diagonal fun r : Leg => coeff c r * x (slot r.1)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact Matrix.ext_iff.mpr (centre_hess hs ht hx) i j
    · rfl
    · exact cross_zero ht hx i j
    · exact leg_hess ht hx i j
  have hd : M.det = sgn * (hess c x).det := by
    unfold M
    rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self]
    rfl
  rw [← hd, he, Matrix.det_fromBlocks_zero₂₁, triangle_det, Matrix.det_diagonal,
    Finset.prod_mul_distrib, leg_prod]
  ring

end HessSlice

open HessSlice in
theorem hess_slice {c : Cub ℚ} (hs : Sym c) (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k) :
    ∃ α : ℚ, α ≠ 0 ∧ ∀ x : V ℚ,
      (∀ i, i ≠ 0 → i ≠ 14 → i ≠ 26 → x i = 0) →
      (hess c x).det = α * (form c x x x) ^ 9 := by
  have hd : c ![0,14,26] ≠ 0 := (ht _ _ _).mpr (by decide +kernel)
  have hp : (∏ i, coeff c i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact (ht _ _ _).mpr ((leg_tri i i i.1).mpr ⟨rfl,rfl⟩)
  have hsg : sgn ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  let a := 2 * c ![0,14,26] ^ 3 * ∏ i, coeff c i
  let b := (6 * c ![0,14,26]) ^ 9
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) hp
  have hb : b ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hd)
  have hn := mul_ne_zero hsg hb
  refine ⟨a / (sgn * b), div_ne_zero ha hn, ?_⟩
  intro x hx
  apply mul_left_cancel₀ hsg
  rw [det_slice hs ht hx, form_slice hs ht hx, mul_pow (6 * c ![0,14,26])]
  calc
    _ = (sgn * b) * (a / (sgn * b)) * (x 0 * x 14 * x 26) ^ 9 := by
      rw [mul_div_cancel₀ _ hn]
    _ = _ := by ring

end MCV
