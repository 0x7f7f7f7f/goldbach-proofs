import Mathlib

theorem Conjectures.LanglandsBridges.V26Part4SimilitudeSpectrumInput : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype I] [DecidableEq I]
      (n : ℕ) (B A : Matrix I I k) (c : k),
      Fintype.card I = 2*n → IsUnit B → B.transpose = B → c ≠ 0 →
      A.transpose * B * A = c • B →
      let S := A.charpoly.roots
      S.card = 2*n ∧ 0 ∉ S ∧ S.prod = A.det ∧
        S.map (fun z => c / z) = S ∧
        (A.det / c^n)^2 = 1 ∧
        ∀ t : k, t ≠ 0 →
          (t • A).charpoly.roots = S.map (fun z => t*z) ∧
          (t • A).det / (t^2*c)^n = A.det / c^n) := by
  classical
  intro k I _ _ _ _ _ n B A c hI hB _ hc h S
  have hBd : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).1 hB).ne_zero
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits _
  have hprod : S.prod = A.det := (Matrix.det_eq_prod_roots_charpoly_of_splits hsplit).symm
  have hcard : S.card = 2 * n := by
    rw [← hI, ← A.charpoly_natDegree_eq_dim]
    exact hsplit.natDegree_eq_card_roots.symm
  have hdet : A.det ^ 2 = c ^ (2 * n) := by
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hI] at h1
    refine mul_right_cancel₀ hBd ?_
    rw [← h1]
    ring
  have hA0 : A.det ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hdet
    exact pow_ne_zero _ hc hdet.symm
  have h0S : (0 : k) ∉ S := fun h0 => hA0 (by rw [← hprod]; exact Multiset.prod_eq_zero h0)
  have hE : ∀ x : k, (x • (1 : Matrix I I k) - A).det = (S.map fun z => x - z).prod := by
    intro x
    have h1 : A.charpoly.eval x = (x • (1 : Matrix I I k) - A).det := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [← h1]
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic A.charpoly_monic]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
  have hR : ∀ (M : Matrix I I k) (S' : Multiset k), (∀ x : k, (x • (1 : Matrix I I k) - M).det = (S'.map fun z => x - z).prod) →
      M.charpoly.roots = S' := by
    intro M S' hM
    have h1 : M.charpoly = (S'.map fun z => Polynomial.X - Polynomial.C z).prod := by
      refine Polynomial.funext fun x => ?_
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, hM, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp
    rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
  have hpm : ∀ (t : k) (f : k → k), (S.map fun z => t * f z).prod = t ^ (2 * n) * (S.map f).prod := by
    intro t f
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  have hxA : ∀ x : k, (x • A - c • (1 : Matrix I I k)).det = (S.map fun z => x * z - c).prod := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h1 : (0 : k) • A - c • (1 : Matrix I I k) = (-c) • (1 : Matrix I I k) := by
        rw [zero_smul, zero_sub, neg_smul]
      rw [h1, Matrix.det_smul, Matrix.det_one, hI, ← Multiset.prod_map_one (m := S), ← hpm (-c) (fun _ => 1)]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      ring
    · have h1 : x • A - c • (1 : Matrix I I k) = (-x) • ((c / x) • (1 : Matrix I I k) - A) := by
        rw [smul_sub, smul_smul, neg_mul, mul_div_cancel₀ _ hx, neg_smul, neg_smul]
        abel
      rw [h1, Matrix.det_smul, hE, hI, ← hpm]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      field_simp
      ring
  refine ⟨hcard, h0S, hprod, ?_, ?_, ?_⟩
  · refine (hR A _ fun x => ?_).symm
    have h1 : (x • (1 : Matrix I I k) - A).det * A.det = (x • A - c • (1 : Matrix I I k)).det := by
      have h2 : (x • (1 : Matrix I I k) - A).transpose * B * A = B * (x • A - c • (1 : Matrix I I k)) := by
        rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sub_mul, sub_mul, h, mul_sub, smul_mul_assoc, one_mul,
          smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one]
      have h3 := congrArg Matrix.det h2
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul] at h3
      refine mul_left_cancel₀ hBd ?_
      rw [← h3]
      ring
    refine mul_right_cancel₀ hA0 ?_
    rw [h1, hxA, ← hprod, Multiset.map_map]
    have h4 : (S.map ((fun z => x - z) ∘ fun z => c / z)).prod * S.prod = (S.map fun z => (x - c / z) * z).prod := by
      rw [Multiset.prod_map_mul, Multiset.map_id']
      rfl
    rw [h4]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => h0S (h ▸ hz)
    field_simp
  · rw [div_pow, hdet, ← pow_mul, mul_comm n 2, div_self (pow_ne_zero _ hc)]
  · intro t ht
    constructor
    · refine hR _ _ fun x => ?_
      have h1 : x • (1 : Matrix I I k) - t • A = t • ((x / t) • (1 : Matrix I I k) - A) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht]
      rw [h1, Matrix.det_smul, hE, hI, ← hpm, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp_apply]
      field_simp
    · rw [Matrix.det_smul, hI, mul_pow, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ ht)]
